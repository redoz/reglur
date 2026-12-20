import ReglurSpec.Rulebooks

namespace ReglurSpec.Execution

chapter "Running a script" where
  description := "A driver carries out a script against the system under test. Each run starts fresh. A disagreement, an interrupted run and a script that never started tell the reader different things."

inductive Status where
  | waiting | running | passed | failed | cutShort | notRun
deriving DecidableEq, Inhabited

@[entity number]
structure Run where
  number : Nat
  scenario : String
  status : Status
  plannedStepCount : Nat
  completedStepCount : Nat
deriving DecidableEq

/-- The same script can be run against different systems, or repeated against one system. -/
@[relationship .manyToOne]
def replays (run : Run) (script : Recording.Script) : Prop :=
  run.scenario = script.scenario

@[lifecycle Run.status]
def progress : Reglur.Lifecycle Status where
  initial := .waiting
  terminal := [.passed, .failed, .cutShort, .notRun]
  transitions := [(.waiting, .running), (.waiting, .notRun), (.running, .passed),
    (.running, .failed), (.running, .cutShort)]

@[invariant "A script that never started has no completed steps"]
def unstarted (run : Run) : Prop :=
  run.status = .notRun → run.completedStepCount = 0

@[invariant "A passing run completed every planned step"]
def complete (run : Run) : Prop :=
  run.status = .passed → run.completedStepCount = run.plannedStepCount

inductive Finding where
  | neverStarted | interrupted | disagreement | agreement
deriving DecidableEq

structure Result where
  plannedStepCount : Nat
  completedStepCount : Nat
  finding : Finding

@[rule "Report a pass only when the entire script agrees with the model"]
def verdict (result : Result) (status : Status) : Prop :=
  status = if result.finding = .neverStarted then .notRun
    else if result.finding = .interrupted then .cutShort
    else if result.finding = .disagreement then .failed
    else if result.completedStepCount = result.plannedStepCount then .passed
    else .running

@[evidence "A passing verdict requires every planned step to be complete"]
theorem passingRun (result : Result) (status : Status) (judged : verdict result status)
    (number : Nat) (scenario : String) :
    complete ⟨number, scenario, status, result.plannedStepCount, result.completedStepCount⟩ := by
  unfold verdict at judged
  subst status
  unfold complete
  dsimp
  repeat' split
  all_goals simp_all

structure Budget where
  step : Nat
  scenarioRemaining : Nat
  runRemaining : Nat

@[rule "Give a step no longer than the time left for the step, the scenario or the whole run"]
def timeAvailable (budget : Budget) (allowed : Nat) : Prop :=
  allowed = min budget.step (min budget.scenarioRemaining budget.runRemaining)

@[evidence "The runner respects all three time limits, even when the remaining time is zero"]
theorem deadline (budget : Budget) (now : Nat) :
    timeAvailable budget
      ((Reglur.Limits.deadline { step := budget.step, runBy := some (now + budget.runRemaining) }
        now (now + budget.scenarioRemaining)).due - now) := by
  simp only [timeAvailable, Reglur.Limits.deadline]
  split <;> split <;> simp_all <;> omega

namespace Observations
chapter "What counts as agreement" where
  description := "The model specifies the expected response, announcements and observations. The driver reports the actual response, announcements and observations. A quick step omits slow observers. An ordinary step includes them again."

structure Observation where
  observer : String
  value : String
deriving DecidableEq

structure ExpectedOutcome where
  responses : List String
  announcements : List String
  observations : List Observation
deriving DecidableEq

structure Report where
  responses : List String
  announcements : Option (List String)
  observations : List Observation
deriving DecidableEq

@[rule "Match each response to its request, even when the actions finish in another order"]
def responses (expected : ExpectedOutcome) (report : Report) : Prop :=
  report.responses = expected.responses

@[rule "When the driver reports announcements, their contents and order must agree"]
def announcements (expected : ExpectedOutcome) (report : Report) : Prop :=
  ∀ supplied ∈ report.announcements.toList, supplied = expected.announcements

@[rule "Require exactly one sighting per requested observer, with its expected value. Reject other observers."]
def observations (expected : ExpectedOutcome) (report : Report) : Prop :=
  (report.observations.map (·.observer)).Nodup ∧
  (∀ view ∈ expected.observations, view ∈ report.observations) ∧
  (∀ view ∈ report.observations, view ∈ expected.observations)

def agreement := rules_for% [responses, announcements, observations]

structure ObserverSelection where
  thorough : Bool
  slow : Bool

@[rule "Consult a slow observer only on thorough steps. Consult other observers on every step."]
def consult (step : ObserverSelection) (required : Bool) : Prop :=
  required = (step.thorough || !step.slow)

end Observations

namespace Concurrency
open Observations
chapter "Taking actions together" where
  description := "Several actions can form one step. The rules must allow at least one order that explains everything the system showed, including what happens later."

structure Replay where
  histories : List (List ExpectedOutcome)
  reports : List Report

def explains (reports : List Report) (history : List ExpectedOutcome) : Prop :=
  history.length = reports.length ∧
    ∀ pair ∈ history.zip reports, agreement.permits pair.1 pair.2 = true

instance (reports : List Report) (history : List ExpectedOutcome) : Decidable (explains reports history) := by
  unfold explains
  infer_instance

/-- Two different orders cannot each explain part of a run if neither explains the whole run. -/
@[rule "Keep exactly the histories that explain all observations so far"]
def consistent (replay : Replay) (remaining : List (List ExpectedOutcome)) : Prop :=
  ∀ history ∈ replay.histories, history ∈ remaining ↔ explains replay.reports history

@[rule "Do not introduce a history the model never allowed"]
def possible (replay : Replay) (remaining : List (List ExpectedOutcome)) : Prop :=
  ∀ history ∈ remaining, history ∈ replay.histories

end Concurrency

namespace Identity
chapter "Names and identities" where
  description := "A handle lets an author refer to something before the system has named it. An own name is supplied by the author. Reglur distinguishes own names between runs."

structure Binding where
  kind : String
  handle : Nat
  name : String
deriving DecidableEq

@[invariant "Within one kind, the same handle always means the same name and different handles have different names"]
def distinct (bindings : List Binding) : Prop :=
  ∀ a ∈ bindings, ∀ b ∈ bindings, a.kind = b.kind → (a.handle = b.handle ↔ a.name = b.name)

@[transition "Once the system names a handle, keep that binding for the rest of the script"]
def retained (before after : List Binding) : Prop :=
  ∀ binding ∈ before, binding ∈ after

end Identity
end ReglurSpec.Execution
