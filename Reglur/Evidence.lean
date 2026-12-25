import Reglur.Replay

namespace Reglur.Evidence
open Lean System

/--
Every line commits to the preceding lines, so a valid prefix can be
read independently of a missing or damaged tail.
-/
structure Cursor where
  count : Nat := 0
  checksum : String := ""
deriving DecidableEq, ToJson, FromJson

def Cursor.advance (cursor : Cursor) (event : Json) : Cursor :=
  ⟨cursor.count + 1, toString (hash (cursor.checksum ++ event.compress))⟩

def Cursor.read (cursor : Cursor) (line : String) : Except String (Cursor × Json) := do
  let record ← Json.parse line
  let event ← record.getObjVal? "event"
  let next := cursor.advance event
  unless record.getObjValD "cursor" == toJson next do
    throw s!"invalid event {next.count}"
  return (next, event)

/--
Snapshot numbers are local to one attempt. Compare the full value on a
hash collision, and release the lookup table when the attempt ends.
-/
private abbrev Snapshots := Std.HashMap String Nat

private def intern (views : List (String × Json)) : StateM (Snapshots × Array Json) Json := do
  let mut refs := []
  for (name, value) in views do
    let key := value.compress
    let (known, added) ← get
    let index := known.getD key known.size
    if index == known.size then set (known.insert key index, added.push value)
    refs := (name, toJson index) :: refs
  return Json.mkObj refs

private def observation (step : StepObservation) : StateM (Snapshots × Array Json) Json := do
  let before ← intern step.seen.before
  let after ← intern step.seen.after
  let prediction ←
    step.prediction.mapM fun p => do
      return Json.mkObj [
        ("returned", p.returned), ("announced", p.announced),
        ("sightings", ← intern p.sightings)
      ]
  return Json.mkObj [
    ("run", step.run), ("step", toJson step.step), ("setup", toJson step.setup),
    ("snapshots", .arr (← get).2), ("before", before), ("after", after),
    ("returned", step.seen.returned), ("announced", step.seen.announced),
    ("observers", toJson step.observers), ("prediction", toJson prediction),
    ("compatibleFutures", toJson step.compatibleFutures), ("checks", toJson step.checks)
  ]

structure Journal where
  file : IO.FS.Handle
  cursor : IO.Ref Cursor
  snapshots : IO.Ref Snapshots
  error : IO.Ref (Option String)

def Journal.create (path : FilePath) : IO Journal := do
  return ⟨
    ← IO.FS.Handle.mk (path / "events.jsonl") .write,
    ← IO.mkRef {},
    ← IO.mkRef {},
    ← IO.mkRef none
  ⟩

/-- Keep write failures separate from the SUT verdict. -/
def Journal.record (journal : Journal) (event : ExecutionEvent) : IO Unit := do
  if (← journal.error.get).isSome then return
  try
    let value ←
      match event with
      | .observed step =>
        let (entry, (known, _)) := (observation step).run (← journal.snapshots.swap {}, #[])
        journal.snapshots.set known
        pure (Json.mkObj [("observed", entry)])
      | .ended .. =>
        journal.snapshots.set {}
        pure (toJson event)
      | _ => pure (toJson event)
    let cursor := (← journal.cursor.get).advance value
    journal.file.putStrLn (Json.mkObj [("cursor", toJson cursor), ("event", value)]).compress
    if event matches .ended .. then journal.file.flush
    journal.cursor.set cursor
  catch problem =>
    journal.error.set (some (toString problem))

def recover (directory : FilePath) (visit : Json → IO Unit) (expected : Option Cursor := none)
    : IO (Cursor × Bool) := do
  let file ← IO.FS.Handle.mk (directory / "events.jsonl") .read
  let mut cursor : Cursor := {}
  repeat
    let line ← file.getLine
    if line.isEmpty then break
    let .ok (next, event) := cursor.read line
      | return (cursor, false)
    visit event
    cursor := next
  if let some final := expected then return (cursor, cursor == final)
  let marker ← try IO.FS.readFile (directory / "complete.json") catch _ => return (cursor, false)
  let .ok record := Json.parse marker
    | return (cursor, false)
  return (cursor, record.getObjValD "events" == toJson cursor)

structure Range where
  run : String
  first : Nat
  last : Nat
  snapshots : Nat
deriving ToJson

private structure Index where
  ranges : Array Range := #[]
  current : Option Range := none
  step : Nat := 0
  awaiting : Bool := false

private def Index.accept (index : Index) (event : Json) : Except String Index := do
  let [(kind, body)] := (← event.getObj?).toList
    | throw "expected a single event"
  let run ← body.getObjValAs? String "run"
  let some previous := index.current
    | do
      unless kind == "started" do
        throw "missing start"
      let first := (index.ranges.back?.map (·.last)).getD 0 + 1
      return { ranges := index.ranges, current := some ⟨run, first, first, 0⟩ }
  unless run == previous.run do
    throw "event belongs to another run"
  let range := { previous with last := previous.last + 1 }
  if kind == "ended" then return { ranges := index.ranges.push range }
  let step ← body.getObjValAs? Nat "step"
  unless step == index.step + 1 do
    throw "unexpected step number"
  if kind == "request" && !index.awaiting then
    return { index with current := some range, awaiting := true }
  unless kind == "observed" && index.awaiting do
    throw "unexpected observation"
  let snapshots := range.snapshots + (← (← body.getObjVal? "snapshots").getArr?).size
  let mut views := [← body.getObjVal? "before", ← body.getObjVal? "after"]
  if let .ok predicted := (body.getObjValD "prediction").getObjVal? "sightings" then
    views := predicted :: views
  for view in views do
    for (_, ref) in (← view.getObj?).toList do
      unless (← ref.getNat?) < snapshots do
        throw "missing snapshot"
  return { ranges := index.ranges, current := some { range with snapshots }, step }

def Journal.verify (journal : Journal) (path : FilePath) (runs : Array String)
    : IO (Cursor × Array Range) := do
  if let some problem ← journal.error.get then throw (IO.userError problem)
  journal.file.flush
  let index ← IO.mkRef ({} : Index)
  let visit := fun event => do index.set (← IO.ofExcept ((← index.get).accept event))
  let (cursor, valid) ← recover path visit (some (← journal.cursor.get))
  unless valid do
    throw (IO.userError s!"damaged evidence after event {cursor.count}")
  let saved ← index.get
  unless saved.current.isNone && saved.ranges.map (·.run) == runs do
    throw (IO.userError "incomplete attempt index")
  return (cursor, saved.ranges)

end Reglur.Evidence
