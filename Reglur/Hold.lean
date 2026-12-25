import Reglur.Runner
import Reglur.Plan

/-!
Evaluate the same laws on predicted observations or on a fresh driver run.
Only fixtures have to agree with the model in a driver law run.
-/

namespace Reglur

open Lean

variable {Model Action Returned Announced : Type}
variable [BEq Model] [BEq Action] [ToJson Action] [ToJson Returned] [ToJson Announced]

private abbrev Applied := Std.HashSet Nat

private def reportUnused (laws : List Law) (applied : Applied) : IO Unit := do
  for law in laws, index in [:laws.length] do
    unless applied.contains index do
      IO.println s!"  never applied: {law.title} (selection {index + 1})"

def lawExitCode (selected applied broken interruptions : Nat) : UInt32 :=
  if broken > 0 then
    1
  else if selected == 0 || applied < selected || interruptions > 0 then
    2
  else
    0

def Results.lawStatus (results : Results) (selected : Nat) : UInt32 :=
  lawExitCode selected results.applied.size results.broken.size
    (results.cutShort.size + results.problems.size + results.notRun)

def Rulebook.holdScript
    (book : Rulebook Model Action Returned Announced) (driver : Driver) (laws : List Law)
    (script : Script Action) (run : String)
    (limits : Limits := {}) (onChecks : List Nat → IO Unit := fun _ => pure ())
    (onResult : Option (Nat → Nat → CheckResult → Json → IO Unit) := none)
    : IO (Nat × Option Broken) := do
  let (steps, ending) ←
    book.runScript driver script run limits none (.laws laws) fun event => do
      unless event.setup do
        onChecks event.checks.applied
      if let some record := onResult then
        for (index, result) in event.checks.results do
          record event.step (index + 1) result event.seen.returned
  match ending with
  | .passed => return (steps, none)
  | .broken broken => return (steps, some broken)
  | .cutShort cut => throw (IO.userError cut.why)
  | .failed failure => throw (IO.userError failure.describe)

private def LawChecks.modelResult (checks : LawChecks) (laws : List Law) (context action : String)
    : Except String (List Nat) := do
  if let some law := checks.stoppedAt laws then
    if let some problem := checks.problem then
      throw s!"{context}: the law \"{law.title}\" could not read the step: {problem}"
    throw s!"{context} ({action}): the rules break the law \"{law.title}\""
  return checks.applied

/-- Indices of the checks that apply, in declaration order. -/
def Rulebook.checkModelStep
    (book : Rulebook Model Action Returned Announced) (context action : String) (seen : Seen)
    : Except String (List Nat) :=
  (evaluateLaws book.laws seen).modelResult book.laws context action

structure ModelChecks where
  applied : Applied := {}
  problem : Option String := none
  broken : Bool := false

def Rulebook.checkModel (book : Rulebook Model Action Returned Announced) (script : Script Action)
    : ModelChecks := Id.run do
  let mut applied : Applied := {}
  let mut model := book.start
  let views := fun m => book.observers.map fun observer => (observer.name, observer.sees m)
  let mut before := views model
  for (step, count) in script.steps.zipIdx 1 do
    let (_, returned, announced, next) :=
      book.foresee ⟨model, []⟩ step (List.range step.actions.length)
    model := next
    let after := views model
    unless step.actions.any book.isFixture do
      let actions := step.actions.map toJson
      let seen : Seen := {
        action := if step.isTogether then none else actions.head?
        group := if step.isTogether then actions else []
        returned
        announced
        before
        after
      }
      let checks := evaluateLaws book.laws seen
      applied := checks.applied.foldl (·.insert ·) applied
      let context := s!"\"{script.name}\", step {count}"
      if let .error problem := checks.modelResult book.laws context (book.describeStep step) then
        return { applied, problem := some problem, broken := checks.problem.isNone }
    before := after
  return { applied }

def Rulebook.modelChecks
    (book : Rulebook Model Action Returned Announced) (scripts : List (Script Action))
    : List ModelChecks :=
  scripts.map book.checkModel

def Rulebook.rulesBreakLaws (book : Rulebook Model Action Returned Announced) : List String :=
  (book.modelChecks book.scripts).filterMap (·.problem)

/-- The `laws` command with no driver: hold the rules to the laws. -/
def Rulebook.holdRulesToLaws
    (book : Rulebook Model Action Returned Announced) (selection : Selection := {})
    : IO UInt32 := do
  let plan ← IO.ofExcept (book.plan { selection with mode := some .laws } (persistent := false))
  let selected := { book with laws := plan.checks.map SelectedCheck.law }
  let results := selected.modelChecks (plan.cases.map PlannedCase.script)
  let problems := results.filterMap (·.problem)
  let broken := results.countP (·.broken)
  let interrupted := problems.length - broken
  let skipped := results.countP fun result => result.problem.isNone && result.applied.isEmpty
  let kept := results.length - problems.length - skipped
  let applied :=
    results.foldl (fun all result => result.applied.fold (·.insert ·) all) ({} : Applied)
  for line in problems.take 10 do
    IO.println line
  reportUnused selected.laws applied
  IO.println
    (s!"rulebook \"{book.name}\": {selected.laws.length} laws, {results.length} scenarios, "
      ++ s!"the rules keep every applicable law in {kept}, and break one in {broken}, "
      ++ s!"{skipped} with no applicable law, {interrupted} interrupted")
  return lawExitCode selected.laws.length applied.size broken interrupted

def Results.describeLaws (results : Results) (name : String) (laws : List Law) (total : Nat)
    : IO Unit := do
  for one in results.broken.toList.take 5 do
    IO.println one.describe
    IO.println ""
  for one in results.cutShort do
    IO.println one.describe
    IO.println ""
  for problem in results.problems do
    IO.eprintln problem
  reportUnused laws results.applied
  let unfinished :=
    (if results.cutShort.isEmpty then "" else s!"{results.cutShort.size} cut short, ")
      ++ (if results.notRun == 0 then "" else s!"{results.notRun} not run, ")
  IO.println
    (s!"rulebook \"{name}\": {laws.length} laws, {total} scenarios, "
      ++ s!"{results.passed} kept every applicable law, {results.broken.size} broke one, "
      ++ s!"{results.skipped} with no applicable law, {unfinished}{results.steps} steps carried \
        out")
  for title in (results.broken.toList.map (·.law)).eraseDups do
    IO.println s!"  broken: {title}"

def Rulebook.holdToLaws
    (book : Rulebook Model Action Returned Announced) (command : String) (arguments : Array String)
    (word : String)
    (only : Option String := none) (limits : Limits := {})
    (onEvaluation : Option (DriverEvaluation → IO Unit) := none) (selection : Selection := {})
    : IO UInt32 := do
  let plan ← IO.ofExcept (book.plan { selection with mode := some .laws } (persistent := false))
  let checks := plan.checks.filter fun c => only.all (c.law.title.contains ·)
  let laws := checks.map SelectedCheck.law
  if laws.isEmpty then
    IO.eprintln "this rulebook states no laws over what can be seen from outside"
    return 2
  let scripts := plan.cases.map fun item => (item.script, s!"{word}-L{item.position}")
  let positions := plan.cases.toArray.map PlannedCase.position
  let results ←
    book.runAll command arguments scripts limits (.laws laws) fun scenario event => do
      if let some emit := onEvaluation then
        let some position := positions[scenario - 1]?
          | throw (IO.userError "unexpected case position")
        for result in event.evaluations position do
          emit result
  results.describeLaws book.name laws scripts.length
  return results.lawStatus laws.length

end Reglur
