import Reglur.Runner

/-!
# Holding the system under test to the laws

The usual run asks the rules what each step should give and compares. This
one compares only setup, so failed fixtures cannot masquerade as evidence.
It carries out the same steps, and at each action asks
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

private def checkSetup (description : String) (checked : Except String (Names × Option Mismatch)) :
    IO Unit :=
  match checked with
  | .ok (_, some mismatch) => throw (IO.userError s!"{description} disagreed on {mismatch.what}")
  | .error problem => throw (IO.userError s!"{description}: {problem}")
  | .ok (_, none) => pure ()

inductive CheckResult where
  | kept | broken | unreadable | incomplete
deriving DecidableEq, ToJson, FromJson

/-- A check on an actual reply. Positions are one-based within this run. -/
structure DriverEvaluation where
  scenario : Nat
  run : String
  step : Nat
  selection : Nat
  result : CheckResult
  returned : Json
deriving ToJson

private structure LawChecks where
  applied : List Nat := []
  broken : Option (Nat × String) := none
  unreadable : Option (Nat × String × String) := none

private def evaluateLaws (laws : List Law) (seen : Seen) : LawChecks := Id.run do
  let mut applied := []
  for law in laws, index in [0:laws.length] do
    match law.check seen with
    | .ok none => continue
    | .ok (some true) => applied := index :: applied
    | .ok (some false) =>
      return { applied := (index :: applied).reverse, broken := some (index, law.title) }
    | .error problem =>
      return { applied := applied.reverse, unreadable := some (index, law.title, problem) }
  return { applied := applied.reverse }

private def LawChecks.results (checks : LawChecks) (complete : Bool) : List (Nat × CheckResult) :=
  let applied := checks.applied.map fun index =>
    let result : CheckResult :=
      if checks.broken.any (·.1 == index) then .broken
      else if complete then .kept else .incomplete
    (index, result)
  match checks.unreadable with
  | none => applied
  | some (index, _, _) => applied ++ [(index, .unreadable)]

private abbrev Applied := Std.HashSet Nat

private def reportUnused (laws : List Law) (applied : Applied) : IO Unit := do
  for law in laws, index in [0:laws.length] do
    unless applied.contains index do
      IO.println s!"  never applied: {law.title} (selection {index + 1})"

def lawExitCode (selected applied broken interruptions : Nat) : UInt32 :=
  if broken > 0 then 1
  else if selected == 0 || applied < selected || interruptions > 0 then 2
  else 0

/-- Carry out one script and hold every action to the laws. Returns how many
steps were carried out, and the first law broken, if any. -/
def Rulebook.holdScript (book : Rulebook Model Action Returned Announced) (driver : Driver)
    (laws : List Law) (script : Script Action) (run : String) (limits : Limits := {})
    (onChecks : List Nat → IO Unit := fun _ => pure ())
    (onResult : Option (Nat → Nat → CheckResult → Json → IO Unit) := none) :
    IO (Nat × Option Broken) := do
  let scenarioBy := (← IO.monoMsNow) + limits.scenario
  let ask (request : Json) : IO Json := do
    IO.ofExcept (← driver.askWithin limits scenarioBy request)
  let started ← ask (toJson (Request.start script.name run : Request Action))
  unless sameJson started (.str "started") do
    throw (IO.userError s!"expected \"started\" from the driver, got {started.compress}")
  let mut possibility : Possibility Model := { model := book.start, names := [] }
  let mut before := book.observers.map fun observer =>
    (observer.name, markOwnNames run (observer.sees book.start))
  let mut count := 0
  for step in script.steps do
    count := count + 1
    let (request, returned, announced, model) :=
      book.foresee possibility step (List.range step.actions.length) run
    let sent := possibility.names.fill Names.neverNamed request
    let answer ← ask sent
    let sightings := book.expectedSightings step model run
    let setup := step.actions.any book.isFixture
    let groupSize := if step.isTogether then some step.actions.length else none
    let report ← IO.ofExcept (readReport (sightings.map Prod.fst) answer step.reportKey groupSize)
    let after := report.sightings
    let checked := compareReport possibility.names returned announced sightings report
    if setup then checkSetup (book.describeStep step) checked
    let (names, _) ← IO.ofExcept checked
    possibility := { model, names }
    if setup then
      if report.announced.isNull then
        throw (IO.userError s!"step {count}: announcements unknown: setup comparison incomplete")
      before := after
      continue
    let seen : Seen := {
      action := if step.isTogether then none else (sent.getObjValD "perform").getObjVal? "action" |>.toOption
      returned := report.returned
      announced := report.announced
      before
      after
    }
    let checks := evaluateLaws laws seen
    onChecks checks.applied
    if let some record := onResult then
      for (index, result) in checks.results (!report.announced.isNull) do
        record count (index + 1) result report.returned
    if let some (_, title, problem) := checks.unreadable then
      throw (IO.userError s!"the law \"{title}\" could not read step {count} of \"{script.name}\": {problem}")
    if let some (_, law) := checks.broken then
      return (count, some {
        script := script.name
        run
        step := count
        steps := script.steps.length
        action := book.describeStep step
        law
        returned := seen.returned
        after
      })
    if report.announced.isNull then
      throw (IO.userError s!"step {count}: announcements unknown: observations incomplete")
    before := after
  return (count, none)

private def LawChecks.modelResult (checks : LawChecks) (context action : String) :
    Except String (List Nat) := do
  if let some (_, title) := checks.broken then
    throw s!"{context} ({action}): the rules break the law \"{title}\""
  if let some (_, title, problem) := checks.unreadable then
    throw s!"{context}: the law \"{title}\" could not read the step: {problem}"
  return checks.applied

/-- Indices of the checks that apply, in declaration order. -/
def Rulebook.checkModelStep (book : Rulebook Model Action Returned Announced)
    (context action : String) (seen : Seen) : Except String (List Nat) :=
  (evaluateLaws book.laws seen).modelResult context action

private structure ModelChecks where
  applied : Applied := {}
  problem : Option String := none
  broken : Bool := false

private def Rulebook.modelChecks (book : Rulebook Model Action Returned Announced) : List ModelChecks :=
  book.scripts.map fun script => Id.run do
    let mut applied : Applied := {}
    let mut model := book.start
    let mut before := book.observers.map fun observer => (observer.name, observer.sees model)
    let mut count := 0
    for step in script.steps do
      count := count + 1
      let mut announced : List Json := []
      let mut responses := #[]
      for action in step.actions do
        let outcome := book.perform model action
        model := outcome.model
        responses := responses.push (toJson outcome.returned)
        announced := announced ++ outcome.announced.map toJson
      let after := book.observers.map fun observer => (observer.name, observer.sees model)
      if step.actions.any book.isFixture then
        before := after
        continue
      let seen : Seen :=
        { action := match step.actions with
            | [action] => some (toJson action)
            | _ => none,
          returned := if let #[single] := responses then single else Json.arr responses,
          announced := Json.arr announced.toArray,
          before := before, after := after }
      let checks := evaluateLaws book.laws seen
      applied := checks.applied.foldl (·.insert ·) applied
      let context := s!"\"{script.name}\", step {count}"
      if let .error problem := checks.modelResult context (book.describeStep step) then
        return { applied, problem := some problem, broken := checks.broken.isSome }
      before := after
    return { applied }

def Rulebook.rulesBreakLaws (book : Rulebook Model Action Returned Announced) : List String :=
  book.modelChecks.filterMap (·.problem)

/-- The `laws` command with no driver: hold the rules to the laws. -/
def Rulebook.holdRulesToLaws (book : Rulebook Model Action Returned Announced) : IO UInt32 := do
  if book.laws.isEmpty then
    IO.eprintln "this rulebook states no laws over what can be seen from outside"
    return 2
  let results := book.modelChecks
  let problems := results.filterMap (·.problem)
  let broken := results.countP (·.broken)
  let interrupted := problems.length - broken
  let skipped := results.countP fun result => result.problem.isNone && result.applied.isEmpty
  let kept := results.length - problems.length - skipped
  let applied := results.foldl (fun all result => result.applied.fold (·.insert ·) all) ({} : Applied)
  for line in problems.take 10 do
    IO.println line
  reportUnused book.laws applied
  IO.println (s!"rulebook \"{book.name}\": {book.laws.length} laws, {results.length} scenarios, " ++
    s!"the rules keep every applicable law in {kept}, and break one in {broken}, " ++
    s!"{skipped} with no applicable law, {interrupted} interrupted")
  return lawExitCode book.laws.length applied.size broken interrupted

/-- The `laws` command: every script, held to the laws alone. `only` keeps the
laws whose title contains the text. -/
def Rulebook.holdToLaws (book : Rulebook Model Action Returned Announced)
    (command : String) (arguments : Array String) (word : String) (only : Option String := none)
    (limits : Limits := {}) (onEvaluation : Option (DriverEvaluation → IO Unit) := none) : IO UInt32 := do
  let laws := match only with
    | some text => book.laws.filter fun law => law.title.contains text
    | none => book.laws
  if laws.isEmpty then
    IO.eprintln "this rulebook states no laws over what can be seen from outside"
    return 2
  let mut current : Option Driver := none
  let mut kept := 0
  let mut skipped := 0
  let mut applied : Applied := {}
  let mut steps := 0
  let mut broken : Array Broken := #[]
  -- Scenarios that could not be finished: the driver stopped, or did not answer in time.
  let mut cutShort : Array String := #[]
  let mut number := 0
  for script in book.scripts do
    number := number + 1
    let driver ← try
        match current with
        | some driver => pure driver
        | none => Driver.connect command arguments book.fingerprint limits
      catch problem =>
        IO.eprintln (toString problem)
        cutShort := cutShort.push s!"CUT SHORT  {script.name}\n      could not start the driver"
        break
    current := some driver
    let checked ← IO.mkRef ({} : Applied)
    let record := fun indices : List Nat => checked.modify fun used => indices.foldl (·.insert ·) used
    let run := s!"{word}-L{number}"
    let observe := onEvaluation.map fun emit => fun step selection result returned =>
      emit { scenario := number, run, step, selection, result, returned }
    let attempt ← try
        pure (Except.ok (← book.holdScript driver laws script run limits record observe))
      catch problem => pure (Except.error (toString problem))
    let selected ← checked.get
    applied := selected.fold (·.insert ·) applied
    match attempt with
    | .ok (carriedOut, found) =>
      steps := steps + carriedOut
      match found with
      | none =>
        if selected.isEmpty then skipped := skipped + 1 else kept := kept + 1
      | some one => broken := broken.push one
    | .error why =>
      -- The driver cannot be asked anything more. The next scenario gets a
      -- new one, unless this keeps happening.
      cutShort := cutShort.push s!"CUT SHORT  {script.name}\n      {why}"
      driver.dismiss
      current := none
      if cutShort.size ≥ 3 then break
  let mut interruptions := cutShort.size
  if let some driver := current then
    try driver.shutdown
    catch problem =>
      IO.eprintln (toString problem)
      interruptions := interruptions + 1
  for one in broken.toList.take 5 do
    IO.println one.describe
    IO.println ""
  for one in cutShort do
    IO.println one
    IO.println ""
  let which := (broken.toList.map (·.law)).eraseDups
  reportUnused laws applied
  let unstarted := book.scripts.length - number
  let unfinished := (if cutShort.isEmpty then "" else s!"{cutShort.size} cut short, ") ++
    (if unstarted == 0 then "" else s!"{unstarted} not run, ")
  IO.println (s!"rulebook \"{book.name}\": {laws.length} laws, {book.scripts.length} scenarios, " ++
    s!"{kept} kept every applicable law, {broken.size} broke one, {skipped} with no applicable law, " ++
    s!"{unfinished}{steps} steps carried out")
  for law in which do
    IO.println s!"  broken: {law}"
  return lawExitCode laws.length applied.size broken.size interruptions

end Reglur
