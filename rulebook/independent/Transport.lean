import Second

namespace Reglur
open Lean Identity

structure Limits where
  step : Nat := 60000
  scenario : Nat := 600000
  run : Option Nat := none

abbrev Process := IO.Process.Child {stdin := .piped, stdout := .piped}

private def send (p : Process) (message : Json) : IO Unit := do
  p.stdin.putStrLn message.compress
  p.stdin.flush

private def discardProcess (p : Process) : IO Unit := do
  if (← p.tryWait).isNone then
    try p.kill catch _ => pure ()
  discard p.wait

-- A timeout or EOF ends this process. Bad JSON is a protocol error.
private def exchange (p : Process) (message : Json) (due : Nat) : IO (Option Json) := do
  let task ← IO.asTask (do send p message; p.stdout.getLine) .dedicated
  repeat
    if let .finished ← IO.getTaskState task then break
    if (← IO.monoMsNow) > due then return none
    IO.sleep 2
  let .ok line ← IO.wait task | return none
  if line.isEmpty then return none
  return some (← IO.ofExcept (Json.parse line))

private def greet (p : Process) (fingerprint : Json) (due : Nat) : IO Unit := do
  let request := Json.mkObj [("hello",Json.mkObj [("protocol",toJson (2 : Nat)),
    ("fingerprint",fingerprint)])]
  let some reply ← exchange p request due | throw (IO.userError "no greeting")
  let hello ← IO.ofExcept (reply.getObjVal? "hello")
  let theirs := hello.getObjValD "fingerprint"
  unless hello.getObjValD "protocol" == toJson (2 : Nat) &&
      (theirs.isNull || fingerprint.isNull || theirs == fingerprint) do
    throw (IO.userError "incompatible greeting")

private def prefixForRun : IO String := do
  let alphabet := "0123456789abcdefghijklmnopqrstuvwxyz".toList
  return String.ofList (← (List.range 6).mapM fun _ => do pure alphabet[← IO.rand 0 35]!)

private inductive Result where
  | passed | failed | interrupted

namespace Book
variable [DecidableEq M] [DecidableEq A] [ToJson A] [ToJson R] [ToJson N]

private def replay (book : Book M A R N) (p : Process) (title run : String)
    (steps : Array (Step A)) (stepLimit endTime : Nat) : IO Result := do
  let ask (key : String) (payload : Json) := do
    let now ← IO.monoMsNow
    let due := min (now + stepLimit) endTime
    exchange p (Json.mkObj [(key,payload.setObjVal! "within" (toJson (due - now)))]) (due + 1500)
  let some started ← ask "start" (Json.mkObj [("scenario",title), ("run",run)])
    | return .interrupted
  unless started == .str "started" do throw (IO.userError "invalid start")
  let mut alternatives := [(book.start, ([] : Bindings))]
  for step in steps do
    let (key,field,actions) := match step.actions with
      | [a] => ("perform","action",toJson a)
      | xs => ("together","actions",toJson xs)
    let requests : List Json := alternatives.map fun (_,names) => Identity.translate run names actions
    let [payload] := requests.eraseDups | throw (IO.userError "ambiguous request")
    let some reply ← ask key (Json.mkObj [(field,payload),("thorough",toJson step.thorough)])
      | return .interrupted
    alternatives ← IO.ofExcept (book.advanceBound run alternatives step reply)
    if alternatives.isEmpty then return .failed
  return .passed

def runDriver (book : Book M A R N) (cmd : String) (args : Array String)
    (limits : Limits := {}) (only : Option String := none) : IO UInt32 := do
  let active ← IO.mkRef (none : Option Process)
  try
    let scripts ← book.scenarios.mapM fun (title,scenario) => do
      pure (title, ← IO.ofExcept (book.record scenario))
    let selected := scripts.zipIdx.filter fun ((title,_),_) => only.all (title.contains ·)
    if selected.isEmpty then return 2
    let prefixText ← prefixForRun
    let now ← IO.monoMsNow
    let endRun := limits.run.map (now + ·)
    let mut failures := 0
    let mut interrupted := 0
    let mut consecutive := 0
    for ((title,steps),i) in selected do
      let now ← IO.monoMsNow
      if consecutive ≥ 3 || endRun.any (· ≤ now) then
        interrupted := interrupted + 1
        break
      if (← active.get).isNone then
        let p ← IO.Process.spawn {cmd,args,stdin := .piped,stdout := .piped}
        active.set (some p)
        greet p (book.vocabulary.getObjValD "fingerprint") (min (now + limits.step) (endRun.getD (now + limits.step)))
      let some p ← active.get | return 2
      let number := toString (i+1)
      let run := prefixText ++ "-" ++ String.ofList (List.replicate (3-number.length) '0') ++ number
      let endScenario := (← IO.monoMsNow) + limits.scenario
      match ← book.replay p title run steps limits.step (min endScenario (endRun.getD endScenario)) with
      | .interrupted =>
        interrupted := interrupted + 1
        consecutive := consecutive + 1
        discardProcess p
        active.set none
      | .failed => failures := failures + 1; consecutive := 0
      | .passed => consecutive := 0
    if let some p ← active.get then
      send p (.str "stop")
      let due := (← IO.monoMsNow) + 1500
      while (← p.tryWait).isNone && (← IO.monoMsNow) < due do IO.sleep 5
    return if failures > 0 then 1 else if interrupted > 0 then 2 else 0
  catch e =>
    IO.eprintln e
    return 2
  finally
    if let some p ← active.get then discardProcess p

end Book
end Reglur
