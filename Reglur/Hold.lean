import Reglur.Runner

/-!
# Holding the system under test to the laws

The usual run asks the rules what each step should give and compares. This
one does not compare. It carries out the same steps, and at each one asks
only whether what the system under test (SUT) showed keeps every law that the
rulebook states over what can be seen from outside.

The rules are still used for two things that have nothing to do with judging:
to choose the steps, and to know which of the SUT's names a step means.
-/

namespace Reglur

open Lean

variable {Model Action Returned Announced : Type}
variable [BEq Model] [BEq Action] [ToJson Action] [ToJson Returned] [ToJson Announced]

/-- A law the SUT broke, and where. -/
structure Broken where
  script   : String
  run      : String
  step     : Nat
  steps    : Nat
  action   : String
  law      : String
  /-- What was seen at that step, for the report. -/
  returned : Json
  after    : List (String × Json)

def Broken.describe (broken : Broken) : String :=
  let shown := broken.after.map fun (observer, view) => s!"\n        {observer}: {view.compress}"
  s!"BROKEN  {broken.script}   (run {broken.run})\n" ++
  s!"      step {broken.step} of {broken.steps}: {broken.action}\n" ++
  s!"      the law: {broken.law}\n" ++
  s!"      it handed back: {broken.returned.compress}\n" ++
  s!"      afterwards the SUT shows:{String.join shown}"

/-- Carry out one script and hold every step to the laws. Returns how many
steps were carried out, and the first law broken, if any. -/
def Rulebook.holdScript (book : Rulebook Model Action Returned Announced) (driver : Driver)
    (laws : List Law) (script : Script Action) (run : String) (limits : Limits := {}) :
    IO (Nat × Option Broken) := do
  let scenarioBy := (← IO.monoMsNow) + limits.scenario
  let ask (request : Json) : IO Json := do
    let now ← IO.monoMsNow
    let deadline := limits.deadline now scenarioBy
    match ← driver.ask (withBudget request (deadline.due - now))
        { deadline with due := deadline.due + limits.grace } with
    | .ok answer => pure answer
    | .error why => throw (IO.userError why)
  let _ ← ask (toJson (Request.start script.name run : Request Action))
  let mut possibility : Possibility Model := { model := book.start, names := [] }
  -- A scenario starts from nothing, so what the observers show at the start
  -- is what they show of a fresh model.
  let mut before := book.observers.map fun observer =>
    (observer.name, markOwnNames run (observer.sees book.start))
  let mut count := 0
  for step in script.steps do
    count := count + 1
    let several := step.actions.length > 1
    let (request, returned, announced, model) :=
      book.foresee possibility step (List.range step.actions.length) run
    let sent := possibility.names.fill Names.neverNamed request
    let answer ← ask sent
    let key := if several then "performedTogether" else "performed"
    let performed := answer.getObjValD key
    let after := ((performed.getObjValD "sightings").getArr?.toOption.getD #[]).toList.filterMap
      fun sighting => do
        let observer ← (sighting.getObjValAs? String "observer").toOption
        return (observer, sighting.getObjValD "view")
    -- The rules are followed along only to know the SUT's names for things.
    let sightings := book.observers.map fun observer =>
      (observer.name, markOwnNames run (observer.sees model))
    let names := match checkAnswer possibility.names returned announced sightings answer key with
      | .ok (learned, _) => learned
      | .error _ => possibility.names
    possibility := { model := model, names := names }
    let seen : Seen :=
      { action := if several then none else (sent.getObjValD "perform").getObjVal? "action" |>.toOption,
        returned := performed.getObjValD "returned",
        announced := performed.getObjValD "announced",
        before := before, after := after }
    for (title, law) in laws do
      match law seen with
      | .error problem =>
        throw (IO.userError s!"the law \"{title}\" could not read step {count} of \"{script.name}\": {problem}")
      | .ok (some false) =>
        return (count, some { script := script.name, run := run, step := count,
                              steps := script.steps.length, action := book.describeStep step,
                              law := title, returned := seen.returned, after := after })
      | .ok _ => pure ()
    before := after
  return (count, none)

/-- The `laws` command: every script, held to the laws alone. `only` keeps the
laws whose title contains the text. -/
def Rulebook.holdToLaws (book : Rulebook Model Action Returned Announced)
    (command : String) (arguments : Array String) (word : String) (only : Option String := none)
    (limits : Limits := {}) : IO UInt32 := do
  let laws := match only with
    | some text => book.laws.filter fun (title, _) => (title.splitOn text).length > 1
    | none => book.laws
  if laws.isEmpty then
    IO.eprintln "this rulebook states no laws over what can be seen from outside"
    return 2
  let driver ← Driver.launch command arguments
  driver.greet book.fingerprint limits
  let mut kept := 0
  let mut steps := 0
  let mut broken : Array Broken := #[]
  let mut number := 0
  for script in book.scripts do
    number := number + 1
    let (carriedOut, found) ← book.holdScript driver laws script s!"{word}-L{number}" limits
    steps := steps + carriedOut
    match found with
    | none => kept := kept + 1
    | some one => broken := broken.push one
  driver.finished.set true
  try driver.tell (toJson (Request.stop : Request Action)) catch _ => pure ()
  let _ ← driver.wait
  for one in broken.toList.take 5 do
    IO.println one.describe
    IO.println ""
  let which := (broken.toList.map (·.law)).eraseDups
  IO.println (s!"rulebook \"{book.name}\": {laws.length} laws, {book.scripts.length} scenarios, " ++
    s!"{kept} kept every law, {broken.size} broke one, {steps} steps carried out")
  for law in which do
    IO.println s!"  broken: {law}"
  return if broken.isEmpty then 0 else 1

end Reglur