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

/-- Carry out one script and hold every action to the laws. Returns how many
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
  let started ← ask (toJson (Request.start script.name run : Request Action))
  unless sameJson started (.str "started") do
    throw (IO.userError s!"expected \"started\" from the driver, got {started.compress}")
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
    -- The rules are followed along only to know the SUT's names for things.
    let sightings := (book.observers.filter fun o => step.thorough || !o.slow).map fun observer =>
      (observer.name, markOwnNames run (observer.sees model))
    let setup := step.actions.any book.isFixture
    let groupSize := if several then some step.actions.length else none
    let report ← IO.ofExcept (readReport (sightings.map Prod.fst) answer key groupSize)
    let after := report.sightings
    let checked := compareReport possibility.names returned announced sightings report
    if setup then checkSetup (book.describeStep step) checked
    let (names, _) ← IO.ofExcept checked
    possibility := { model := model, names := names }
    if setup then
      before := after
      continue
    let seen : Seen :=
      { action := if several then none else (sent.getObjValD "perform").getObjVal? "action" |>.toOption,
        returned := report.returned,
        announced := report.announced,
        before := before, after := after }
    for ⟨title, law, _⟩ in laws do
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

/-- Indices of the checks that apply, in declaration order. -/
def Rulebook.checkModelStep (book : Rulebook Model Action Returned Announced)
    (context action : String) (seen : Seen) : Except String (List Nat) := do
  let mut applied := []
  for law in book.laws, i in [0:book.laws.length] do
    match law.check seen with
    | .ok (some false) =>
      throw s!"{context} ({action}): the rules break the law \"{law.title}\""
    | .error problem =>
      throw s!"{context}: the law \"{law.title}\" could not read the step: {problem}"
    | .ok (some true) => applied := i :: applied
    | .ok none => pure ()
  return applied.reverse

/-- Hold the rules themselves to the laws: every script, with what the rules
give at each step in place of what a SUT shows. A law the rules break is
either a mistake in the rules or a law that says too much. Returns one line
for each script that breaks a law. -/
def Rulebook.rulesBreakLaws (book : Rulebook Model Action Returned Announced) : List String :=
  book.scripts.filterMap fun script => Id.run do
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
      if let .error problem := book.checkModelStep s!"\"{script.name}\", step {count}" (book.describeStep step) seen then
        return some problem
      before := after
    return none

/-- The `laws` command with no driver: hold the rules to the laws. -/
def Rulebook.holdRulesToLaws (book : Rulebook Model Action Returned Announced) : IO UInt32 := do
  if book.laws.isEmpty then
    IO.eprintln "this rulebook states no laws over what can be seen from outside"
    return 2
  let broken := book.rulesBreakLaws
  for line in broken.take 10 do
    IO.println line
  IO.println (s!"rulebook \"{book.name}\": {book.laws.length} laws, {book.scripts.length} scenarios, " ++
    s!"the rules keep every law in {book.scripts.length - broken.length}, and break one in {broken.length}")
  return if broken.isEmpty then 0 else 1

/-- The `laws` command: every script, held to the laws alone. `only` keeps the
laws whose title contains the text. -/
def Rulebook.holdToLaws (book : Rulebook Model Action Returned Announced)
    (command : String) (arguments : Array String) (word : String) (only : Option String := none)
    (limits : Limits := {}) : IO UInt32 := do
  let laws := match only with
    | some text => book.laws.filter fun law => law.title.contains text
    | none => book.laws
  if laws.isEmpty then
    IO.eprintln "this rulebook states no laws over what can be seen from outside"
    return 2
  let mut current : Option Driver := none
  let mut kept := 0
  let mut steps := 0
  let mut broken : Array Broken := #[]
  -- Scenarios that could not be finished: the driver stopped, or did not answer in time.
  let mut cutShort : Array String := #[]
  let mut number := 0
  for script in book.scripts do
    number := number + 1
    let driver ← match current with
      | some driver => pure driver
      | none => Driver.connect command arguments book.fingerprint limits
    current := some driver
    let attempt ← try
        pure (Except.ok (← book.holdScript driver laws script s!"{word}-L{number}" limits))
      catch problem => pure (Except.error (toString problem))
    match attempt with
    | .ok (carriedOut, found) =>
      steps := steps + carriedOut
      match found with
      | none => kept := kept + 1
      | some one => broken := broken.push one
    | .error why =>
      -- The driver cannot be asked anything more. The next scenario gets a
      -- new one, unless this keeps happening.
      cutShort := cutShort.push s!"CUT SHORT  {script.name}\n      {why}"
      driver.dismiss
      current := none
      if cutShort.size ≥ 3 then break
  if let some driver := current then
    driver.finished.set true
    try driver.tell (toJson (Request.stop : Request Action)) catch _ => pure ()
    let _ ← driver.wait
  for one in broken.toList.take 5 do
    IO.println one.describe
    IO.println ""
  for one in cutShort do
    IO.println one
    IO.println ""
  let which := (broken.toList.map (·.law)).eraseDups
  let unfinished := if cutShort.isEmpty then "" else s!"{cutShort.size} cut short, "
  IO.println (s!"rulebook \"{book.name}\": {laws.length} laws, {book.scripts.length} scenarios, " ++
    s!"{kept} kept every law, {broken.size} broke one, {unfinished}{steps} steps carried out")
  for law in which do
    IO.println s!"  broken: {law}"
  -- A broken law is a verdict. A scenario that could not be finished is not one.
  return if !broken.isEmpty then 1 else if !cutShort.isEmpty then 2 else 0

end Reglur
