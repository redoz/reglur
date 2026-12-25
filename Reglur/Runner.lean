import Reglur.Runner.Driver
import Reglur.Runner.Concurrency
import Reglur.Runner.Checks

/-! # Running scripts against the system under test -/

namespace Reglur

open Lean

variable {Model Action Returned Announced : Type}
variable [BEq Model] [ToJson Action] [ToJson Returned] [ToJson Announced]

/-- The runner could not finish comparing the script. -/
structure CutShort where
  script : String
  run : String
  step : Nat -- 0 when it never got started
  steps : Nat
  action : String
  why : String
  stopWorker : Bool := false
deriving ToJson

def CutShort.describe (cut : CutShort) : String :=
  let place :=
    if cut.step == 0 then
      "      at the start"
    else
      s!"      step {cut.step} of {cut.steps}: {cut.action}"
  s!"CUT SHORT  {cut.script}   (run {cut.run})\
    \n{place}\
    \n      {cut.why}"

/-- How one script ended. -/
inductive Ending where
  | passed
  | failed (failure : Failure)
  | broken (violation : Broken)
  | cutShort (cut : CutShort)
deriving ToJson

inductive Judgment where
  | compare
  | laws (selected : List Law)

inductive ExecutionEvent where
  | started (run : String)
  | request (run : String) (step : Nat) (body : Json)
  | observed (observation : StepObservation)
  | ended (run : String) (ending : Ending)
deriving ToJson

abbrev Recorder := ExecutionEvent → IO Unit

def Judgment.isComparison : Judgment → Bool
  | .compare => true
  | .laws _ => false

private def Step.requestFor
    (step : Step Action) (possibilities : List (Possibility Model)) (run script : String)
    (index : Nat)
    : IO Json := do
  let request := step.requestJson run
  let first :: others := possibilities
    | do
      let some plain := Names.fill? [] (fun _ _ => none) request
        | throw (IO.userError "no compatible history resolves the handles in this step")
      return plain
  let message := first.names.fill Names.neverNamed request
  for state in others do
    unless sameJson message (state.names.fill Names.neverNamed request) do
      throw (IO.userError
        (s!"\"{script}\", step {index}: the step names something whose name depends on " ++ "which \
          of the steps taken together came first, so there is no one thing to ask of the SUT"))
  return message

private def recordProbes (reached : IO.Ref (Array (Nat × String))) (index : Nat) (report : Json)
    : IO Unit := do
  let .arr places := report.getObjValD "reached"
    | return
  for place in places do
    if let .str source := place then reached.modify (·.push (index, source))

private structure Comparison (Model : Type) where
  standing : List (Possibility Model) := []
  mismatch : Option Mismatch := none
  prediction : Option DriverReport := none

private def Rulebook.matchStep
    (book : Rulebook Model Action Returned Announced) (possibilities : List (Possibility Model))
    (step : Step Action) (run : String) (answer : Json) (report : DriverReport)
    (requireMatch : Bool)
    : Except String (Comparison Model) := do
  let asWritten := List.range step.actions.length
  let unique := possibilities.length == 1
  let mut result : Comparison Model := {}
  for state in possibilities do
    if step.isTogether then
      for next in ← book.waysTogether state step answer run do
        unless result.standing.any next.same do
          result := { result with standing := next :: result.standing }

    -- Report a failure against the written order, even when other orders were tried.
    let (_, returned, announced, model) := book.foresee state step asWritten run
    let sightings := book.expectedSightings step model run
    let (names, mismatch) ← compareReport state.names returned announced sightings report
    if result.mismatch.isNone then result := { result with mismatch }
    if !step.isTogether then
      if unique then
        let resolve := names.fill Names.yetToBeNamed
        let expected := sightings.map fun (name, view) => (name, resolve view)
        result := { result with prediction := some ⟨resolve returned, resolve announced, expected⟩ }
      let next := { model, names : Possibility Model }
      if (!requireMatch || mismatch.isNone) && ! result.standing.any next.same then
        result := { result with standing := next :: result.standing }
  return { result with standing := result.standing.reverse }

private def maxPossibilities := 2000

/--
Run one script from a fresh start. `run` is the text that sets this run
apart from every other. Returns how many steps were carried out, and how it
ended.
-/
def Rulebook.runScript
    (book : Rulebook Model Action Returned Announced) (driver : Driver) (script : Script Action)
    (run : String)
    (limits : Limits := {}) (reached : Option (IO.Ref (Array (Nat × String))) := none)
    (judgment := Judgment.compare) (observe : StepObservation → IO Unit := fun _ => pure ())
    (record : Recorder := fun _ => pure ())
    : IO (Nat × Ending) := do
  let scenarioBy := (← IO.monoMsNow) + limits.scenario
  let cut (step : Nat) (action why : String) (stopWorker := false) : Ending :=
    .cutShort {
      script := script.name
      run
      step
      steps := script.steps.length
      action
      why
      stopWorker
    }
  let ask := driver.askWithin limits scenarioBy
  let started ←
    match ← ask (toJson (Request.start script.name run : Request Action)) with
    | .ok started => pure started
    | .error why => return (0, cut 0 "" why)
  if ! sameJson started (Json.str "started") then
    throw (IO.userError s!"expected \"started\" from the driver, got {started.compress}")
  let mut possibilities : List (Possibility Model) := [{ model := book.start, names := [] }]
  let mut before :=
    book.observers.map fun observer => (observer.name, markOwnNames run (observer.sees book.start))
  let mut count := 0
  for step in script.steps do
    count := count + 1
    let action := book.describeStep step
    let request ←
      try
        step.requestFor possibilities run script.name count
      catch problem =>
        return (count - 1, cut count action (toString problem) true)
    record (.request run count request)
    let reply ←
      try
        ask request
      catch problem =>
        return (count, cut count action (toString problem) true)
    let answer ←
      match reply with
      | .ok answer => pure answer
      | .error why => return (count, cut count action why)
    if let some log := reached then
      unless step.actions.any book.isFixture do
        recordProbes log count (answer.getObjValD step.reportKey)

    let observers :=
      book.observers.filterMap fun o => if step.thorough || !o.slow then some o.name else none
    let size := if step.isTogether then some step.actions.length else none
    let report ←
      match readReport observers answer step.reportKey size with
      | .ok report => pure report
      | .error why =>
        return (
          count,
          cut count action s!"the driver's answer has the wrong shape ({why}): {answer.compress}"
            true
        )
    let setup := step.actions.any book.isFixture
    let seen : Seen := {
      action := ((request.getObjValD "perform").getObjVal? "action").toOption
      group := ((request.getObjValD "together").getObjValAs? (List Json) "actions").toOption.getD []
      returned := report.returned
      announced := report.announced
      before
      after := report.sightings
    }
    let laws :=
      match judgment with
      | .compare => []
      | .laws laws => if setup then [] else laws
    let checks := evaluateLaws laws seen
    let compare := judgment.isComparison || setup
    let matched := book.matchStep possibilities step run answer report compare
    let futures := if step.isTogether then matched.toOption.map (·.standing.length) else none
    observe
      ⟨run, count, setup, seen, matched.toOption.bind (·.prediction), checks, observers, futures⟩
    if let some law := checks.stoppedAt laws then
      if let some problem := checks.problem then
        return (
          count,
          cut count action
            s!"the law \"{law.title}\" could not read step {count} of \"{script.name}\": {problem}"
        )
      return (
        count,
        .broken ⟨
          script.name,
          run,
          count,
          script.steps.length,
          action,
          law.title,
          seen.returned,
          seen.after
        ⟩
      )
    let result ←
      match matched with
      | .ok result => pure result
      | .error problem => return (count, cut count action problem true)
    if result.standing.isEmpty && compare then
      let some mismatch := result.mismatch
        | return (count, cut count action "there is nothing the rules allow at this step" true)
      if !judgment.isComparison then
        return (count, cut count action s!"setup disagreed on {mismatch.what}")
      return (
        count,
        .failed ⟨script.name, run, count, script.steps.length, action, mismatch, step.isTogether⟩
      )
    if report.announced.isNull then
      return (count, cut count action "announcements unknown: comparison incomplete")
    if result.standing.length > maxPossibilities then
      return (
        count,
        cut count action
          s!"more than {maxPossibilities} ways things may stand now: take fewer steps together" true
      )
    before := seen.after
    possibilities := result.standing
  return (count, .passed)

/-- What came of running some scripts with one driver. -/
structure RunSummary where
  problems : Array String := #[]
  notRun : Nat := 0
  stopped : Option String := none

structure Results where
  passed : Nat := 0
  steps : Nat := 0 -- steps actually carried out
  failures : Array Failure := #[]
  broken : Array Broken := #[]
  applied : Std.HashSet Nat := {}
  skipped : Nat := 0
  cutShort : Array CutShort := #[]
  problems : Array String := #[]
  /--
  Scenarios that were never started, because the run was out of time or
  the driver kept stopping.
  -/
  notRun : Nat := 0
  stopped : Option String := none

def Results.merge (a b : Results) : Results := {
  passed := a.passed + b.passed
  steps := a.steps + b.steps
  failures := a.failures ++ b.failures
  broken := a.broken ++ b.broken
  applied := b.applied.fold (·.insert ·) a.applied
  skipped := a.skipped + b.skipped
  cutShort := a.cutShort ++ b.cutShort
  problems := a.problems ++ b.problems
  notRun := a.notRun + b.notRun
  stopped := a.stopped <|> b.stopped
}

def Results.exitCode (results : Results) : UInt32 :=
  if results.failures.size + results.broken.size > 0 then
    1
  else if results.cutShort.size + results.problems.size + results.notRun > 0 then
    2
  else
    0

/--
Run the given scripts with one driver at a time, one after another. Each
script comes with the text that sets its run apart.

A scenario that is cut short leaves its driver stopped, so the next scenario
gets a new one. After three in a row the rest are left: something is wrong
that more scenarios will not get past.
-/
def Rulebook.runEach
    (book : Rulebook Model Action Returned Announced) (command : String) (arguments : Array String)
    (scripts : List (Script Action × String)) (limits : Limits) (judgment : Judgment)
    (observe : Nat → StepObservation → IO Unit) (record : Recorder)
    (finish : Nat → Ending → IO Unit)
    : IO RunSummary := do
  let mut results : RunSummary := {}
  let mut current : Option Driver := none
  let mut cuts := 0
  let total := scripts.length
  for (script, run) in scripts, index in [0:total] do
    let now ← IO.monoMsNow
    let outOfTime := limits.runBy.any (· < now)
    if outOfTime || cuts >= 3 then
      let reason := if outOfTime then "run deadline" else "three interruptions"
      results := { results with notRun := total - index, stopped := some reason }
      break
    let driver ←
      match current with
      | some driver => pure driver
      | none =>
        try
          Driver.connect command arguments book.fingerprint limits
        catch problem =>
          return {
            results with
            notRun := total - index
            stopped := some "driver unavailable"
            problems := #[toString problem]
          }
    current := some driver
    let collect := fun (event : StepObservation) => do
      observe (index + 1) event
      record (.observed event)
    record (.started run)
    let (steps, ending) ←
      try
        runScript book driver script run limits none judgment collect record
      catch problem =>
        let cut : CutShort := {
          script := script.name
          run
          step := 0
          steps := script.steps.length
          action := ""
          why := toString problem
          stopWorker := true
        }
        pure (0, Ending.cutShort cut)
    record (.ended run ending)
    try
      finish steps ending
    catch problem =>
      driver.dismiss
      throw problem
    if let .cutShort cut := ending then
      cuts := cuts + 1
      driver.dismiss
      current := none
      if judgment.isComparison && cut.stopWorker then
        return { results with notRun := total - index - 1, stopped := some cut.why }
    else if judgment.isComparison then
      cuts := 0
  if let some driver := current then
    try
      driver.shutdown
    catch problem =>
      return { results with problems := #[toString problem] }
  return results

def Rulebook.runAll
    (book : Rulebook Model Action Returned Announced) (command : String) (arguments : Array String)
    (scripts : List (Script Action × String))
    (limits : Limits := {}) (judgment := Judgment.compare)
    (observe : Nat → StepObservation → IO Unit := fun _ _ => pure ())
    (record : Recorder := fun _ => pure ())
    : IO Results := do
  let results ← IO.mkRef ({} : Results)
  let applied ← IO.mkRef ({} : Std.HashSet Nat)
  let collect := fun index (event : StepObservation) => do
    unless event.checks.results.isEmpty do
      applied.modify fun all => event.checks.applied.foldl (·.insert ·) all
    observe index event
  let summary ←
    book.runEach command arguments scripts limits judgment collect record fun steps ending => do
      let used ← applied.swap {}
      results.modify fun prior => Id.run do
        let completed := judgment.isComparison || !(ending matches .cutShort _)
        let r := {
          prior with
          applied := used.fold (·.insert ·) prior.applied
          steps := prior.steps + if completed then steps else 0
        }
        return match ending with
          | .passed =>
            if !judgment.isComparison && used.isEmpty then {
              r with
              skipped := r.skipped + 1
            }
            else {
              r with
              passed := r.passed + 1
            }
          | .broken b => { r with broken := r.broken.push b }
          | .failed f => { r with failures := r.failures.push f }
          | .cutShort c => { r with cutShort := r.cutShort.push c }
  return {
    (← results.get) with
    problems := summary.problems
    notRun := summary.notRun
    stopped := summary.stopped
  }

end Reglur
