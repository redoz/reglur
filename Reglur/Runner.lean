import Reglur.Runner.Driver
import Reglur.Runner.Concurrency

/-! # Running scripts against the system under test -/

namespace Reglur

open Lean

variable {Model Action Returned Announced : Type}
variable [BEq Model] [ToJson Action] [ToJson Returned] [ToJson Announced]

/-- The runner could not finish comparing the script. -/
structure CutShort where
  script : String
  run    : String
  step   : Nat      -- 0 when it never got started
  steps  : Nat
  action : String
  why    : String
  stopWorker : Bool := false

def CutShort.describe (cut : CutShort) : String :=
  let place := if cut.step == 0 then "      at the start"
    else s!"      step {cut.step} of {cut.steps}: {cut.action}"
  s!"CUT SHORT  {cut.script}   (run {cut.run})\n{place}\n      {cut.why}"

/-- How one script ended. -/
inductive Ending where
  | passed
  | failed (failure : Failure)
  | cutShort (cut : CutShort)

private def Step.requestFor (step : Step Action) (possibilities : List (Possibility Model))
    (run script : String) (index : Nat) : IO Json := do
  let request := step.requestJson run
  let requests : List String := possibilities.map fun state =>
    (state.names.fill Names.neverNamed request).compress
  let [agreed] := requests.eraseDups
    | throw (IO.userError (
        s!"\"{script}\", step {index}: the step names something whose name depends on " ++
        "which of the steps taken together came first, so there is no one thing to ask of the SUT"))
  let .ok message := Json.parse agreed
    | throw (IO.userError "the request could not be written")
  return message

private def recordProbes (reached : IO.Ref (Array (Nat × String))) (index : Nat)
    (report : Json) : IO Unit := do
  let .arr places := report.getObjValD "reached" | return
  for place in places do
    if let .str source := place then reached.modify (·.push (index, source))

private def Rulebook.matchStep (book : Rulebook Model Action Returned Announced)
    (possibilities : List (Possibility Model)) (step : Step Action) (run : String) (answer : Json) :
    Except String (List (Possibility Model) × Option Mismatch) := do
  let asWritten := List.range step.actions.length
  let mut matchesFound : List (Possibility Model) := []
  let mut firstMismatch := none
  for state in possibilities do
    if step.isTogether then
      for result in ← book.waysTogether state step answer run do
        unless matchesFound.any result.same do matchesFound := matchesFound ++ [result]

    -- Report a failure against the written order, even when other orders were tried.
    let (_, returned, announced, model) := book.foresee state step asWritten run
    let sightings := book.expectedSightings step model run
    match ← checkAnswer state.names returned announced sightings answer step.reportKey with
    | (_, some mismatch) =>
      if firstMismatch.isNone then firstMismatch := some mismatch
    | (names, none) =>
      let result : Possibility Model := { model, names }
      unless step.isTogether || matchesFound.any result.same do matchesFound := matchesFound ++ [result]
  return (matchesFound, firstMismatch)

private def maxPossibilities := 2000

/-- Run one script from a fresh start. `run` is the text that sets this run
apart from every other. Returns how many steps were carried out, and how it
ended. -/
def Rulebook.runScript (book : Rulebook Model Action Returned Announced) (driver : Driver)
    (script : Script Action) (run : String) (limits : Limits := {})
    (reached : Option (IO.Ref (Array (Nat × String))) := none) : IO (Nat × Ending) := do
  let scenarioBy := (← IO.monoMsNow) + limits.scenario
  let cut (step : Nat) (action why : String) (stopWorker := false) : Ending :=
    .cutShort { script := script.name, run, step, steps := script.steps.length, action, why, stopWorker }
  let ask := driver.askWithin limits scenarioBy
  let started ← match ← ask (toJson (Request.start script.name run : Request Action)) with
    | .ok started => pure started
    | .error why => return (0, cut 0 "" why)
  if !sameJson started (Json.str "started") then
    throw (IO.userError s!"expected \"started\" from the driver, got {started.compress}")
  let mut possibilities : List (Possibility Model) := [{ model := book.start, names := [] }]
  let mut count := 0
  for step in script.steps do
    count := count + 1
    let request ← step.requestFor possibilities run script.name count
    let reply ← try ask request catch problem =>
      return (count, cut count (book.describeStep step) (toString problem) true)
    let answer ← match reply with
      | .ok answer => pure answer
      | .error why => return (count, cut count (book.describeStep step) why)
    if let some log := reached then
      unless step.actions.any book.isFixture do
        recordProbes log count (answer.getObjValD step.reportKey)

    let (standing, firstMismatch) ← match book.matchStep possibilities step run answer with
      | .ok result => pure result
      | .error problem =>
        let why := s!"the driver's answer has the wrong shape ({problem}): {answer.compress}"
        return (count, cut count (book.describeStep step) why true)
    if standing.isEmpty then
      let some mismatch := firstMismatch
        | throw (IO.userError "there is nothing the rules allow at this step")
      return (count, .failed {
        script := script.name
        run
        step := count
        steps := script.steps.length
        action := book.describeStep step
        mismatch
        together := step.isTogether
      })
    if ((answer.getObjValD step.reportKey).getObjValD "announced").isNull then
      return (count, cut count (book.describeStep step) "announcements unknown: comparison incomplete")
    if standing.length > maxPossibilities then
      throw (IO.userError (
        s!"\"{script.name}\", step {count}: more than {maxPossibilities} ways things may stand now, each as " ++
        "good as the others: take fewer steps together"))
    possibilities := standing
  return (count, .passed)

/-- What came of running some scripts with one driver. -/
structure Results where
  passed   : Nat := 0
  steps    : Nat := 0             -- steps actually carried out
  failures : Array Failure := #[]
  cutShort : Array CutShort := #[]
  problems : Array String := #[]
  /-- Scenarios that were never started, because the run was out of time or
  the driver kept stopping. -/
  notRun   : Nat := 0

def Results.merge (a b : Results) : Results :=
  { passed := a.passed + b.passed
    steps := a.steps + b.steps
    failures := a.failures ++ b.failures
    cutShort := a.cutShort ++ b.cutShort
    problems := a.problems ++ b.problems
    notRun := a.notRun + b.notRun }

def Results.exitCode (results : Results) : UInt32 :=
  if results.failures.size > 0 then 1
  else if results.cutShort.size + results.problems.size + results.notRun > 0 then 2
  else 0

/-- Run the given scripts with one driver at a time, one after another. Each
script comes with the text that sets its run apart.

A scenario that is cut short leaves its driver stopped, so the next scenario
gets a new one. After three in a row the rest are left: something is wrong
that more scenarios will not get past. -/
def Rulebook.runAll (book : Rulebook Model Action Returned Announced)
    (command : String) (arguments : Array String) (scripts : List (Script Action × String))
    (limits : Limits := {}) : IO Results := do
  let mut results : Results := {}
  let mut current : Option Driver := none
  let mut cutInARow := 0
  let total := scripts.length
  for (script, run) in scripts, index in [0:total] do
    let now ← IO.monoMsNow
    let outOfTime := limits.runBy.any (· < now)
    if outOfTime || cutInARow >= 3 then
      results := { results with notRun := total - index }
      break
    let driver ← match current with
      | some driver => pure driver
      | none =>
        try Driver.connect command arguments book.fingerprint limits
        catch problem =>
          return { results with notRun := total - index, problems := #[toString problem] }
    current := some driver
    let (steps, ending) ← try runScript book driver script run limits
      catch problem =>
        driver.dismiss
        let cut : CutShort := {
          script := script.name, run, step := 0, steps := script.steps.length
          action := "", why := toString problem, stopWorker := true
        }
        return { results with notRun := total - index - 1, cutShort := results.cutShort.push cut }
    results := { results with steps := results.steps + steps }
    match ending with
    | .passed =>
      results := { results with passed := results.passed + 1 }
      cutInARow := 0
    | .failed failure =>
      results := { results with failures := results.failures.push failure }
      cutInARow := 0
    | .cutShort cut =>
      results := { results with cutShort := results.cutShort.push cut }
      cutInARow := cutInARow + 1
      driver.dismiss
      current := none
      if cut.stopWorker then return { results with notRun := total - index - 1 }
  if let some driver := current then
    try driver.shutdown
    catch problem => return { results with problems := #[toString problem] }
  return results

end Reglur
