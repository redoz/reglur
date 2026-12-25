import Reglur.Runner.Answers

namespace Reglur
open Lean

inductive CheckResult where
  | kept | broken | unreadable | incomplete
deriving DecidableEq, ToJson, FromJson

def CheckResult.readable : CheckResult → Bool
  | .kept | .broken => true
  | _ => false

/-- The visited prefix of the selection. A missing result inside it means
the check did not apply. Beyond it no check was attempted. -/
structure LawChecks where
  visited : Nat := 0
  results : Array (Nat × CheckResult) := #[]
  problem : Option String := none
deriving ToJson

def evaluateLaws (laws : List Law) (seen : Seen) : LawChecks := Id.run do
  let mut results : Array (Nat × CheckResult) := #[]
  for law in laws, index in [:laws.length] do
    match law.check seen with
    | .ok none => continue
    | .ok (some true) =>
      results := results.push (index, if seen.announced.isNull then .incomplete else .kept)
    | .ok (some false) =>
      return ⟨index+1, results.push (index, .broken), none⟩
    | .error problem =>
      return ⟨index+1, results.push (index, .unreadable), some problem⟩
  return ⟨laws.length, results, none⟩

def LawChecks.applied (checks : LawChecks) : List Nat :=
  checks.results.toList.filterMap fun (i, result) => if result == .unreadable then none else some i

def LawChecks.stoppedAt (checks : LawChecks) (laws : List Law) : Option Law := do
  let (index, result) ← checks.results.back?
  guard (result == .broken || result == .unreadable)
  laws[index]?

/-- One validated exchange. All checks at this step share the same views.
The first before-view is the initial model; later ones are driver observations. -/
structure StepObservation where
  run : String
  step : Nat
  setup : Bool
  seen : Seen
  prediction : Option DriverReport
  checks : LawChecks
  observers : List String
  compatibleFutures : Option Nat
deriving ToJson

/-- A check on an actual reply. Positions are one-based within this run. -/
structure DriverEvaluation where
  scenario : Nat
  run : String
  step : Nat
  selection : Nat
  result : CheckResult
  returned : Json
deriving ToJson

def StepObservation.evaluations (step : StepObservation) (scenario : Nat) :
    Array DriverEvaluation :=
  step.checks.results.map fun (index, result) =>
    ⟨scenario, step.run, step.step, index + 1, result, step.seen.returned⟩

structure Broken where
  script   : String
  run      : String
  step     : Nat
  steps    : Nat
  action   : String
  law      : String
  returned : Json
  after    : List (String × Json)
deriving ToJson

def Broken.describe (broken : Broken) : String :=
  let shown := broken.after.map fun (observer, view) => s!"\n        {observer}: {view.compress}"
  s!"BROKEN  {broken.script}   (run {broken.run})\n" ++
  s!"      step {broken.step} of {broken.steps}: {broken.action}\n" ++
  s!"      the law: {broken.law}\n" ++
  s!"      it handed back: {broken.returned.compress}\n" ++
  s!"      afterwards the SUT shows:{String.join shown}"

end Reglur
