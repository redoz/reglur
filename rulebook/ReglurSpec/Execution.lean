import ReglurSpec.Rulebooks

namespace ReglurSpec.Execution

chapter "Running a script" where
  description := "A driver runs a script against the system under test. Each run starts fresh. Reglur distinguishes a disagreement from an interruption. It also reports scripts that never started."

inductive Status where
  | waiting
  | running
  | passed
  | failed
  | cutShort
  | notRun
deriving DecidableEq, Inhabited

/--
A run is one attempt to replay a script against the system under test. A disagreement
fails the run. An interruption can leave it incomplete without establishing a disagreement.
-/
@[entity number]
structure Run where
  number : Nat
  scenario : String
  status : Status
  plannedStepCount : Nat
  completedStepCount : Nat
deriving DecidableEq

/-- A driver can run the same script against different systems or repeat it against one system. -/
@[relationship .manyToOne]
def replays (run : Run) (script : Recording.Script) : Prop := run.scenario = script.scenario

@[lifecycle Run.status]
def progress : Reglur.Lifecycle Status where
  initial := .waiting
  terminal := [.passed, .failed, .cutShort, .notRun]
  transitions := [
    (.waiting, .running), (.waiting, .notRun), (.running, .passed),
    (.running, .failed), (.running, .cutShort)
  ]

@[invariant "If a script never started, its completed step count must be zero."]
def unstarted (run : Run) : Prop :=
  requirement% run "If the status is Not run, the completed step count must be 0."

@[invariant "A passing run must complete every planned step."]
def complete (run : Run) : Prop :=
  requirement% run "If the status is Passed, the completed step count must be the planned step count."

/--
Replay begins when the runner attempts to start the script. An interruption
at this point can cut the run short before the first step.
-/
@[rule "When replay begins, the runner must change a waiting run to Running before it counts any steps."]
def startReplay (before after : Run) : Prop :=
  before.status = .waiting ∧ before.completedStepCount = 0
    ∧ after = { before with status := .running }

inductive Finding where
  | neverStarted
  | interrupted
  | disagreement
  | agreement
deriving DecidableEq

structure Result where
  plannedStepCount : Nat
  completedStepCount : Nat
  finding : Finding

/--
If replay stops without a known disagreement, the run is cut short.
If the results agree so far, replay continues until all steps finish.
-/
@[rule "A disagreement fails the run. A run passes only if every planned step agrees with the model."]
def verdict (result : Result) (status : Status) : Prop :=
  status
    = if result.finding = .neverStarted then
        .notRun
      else if result.finding = .interrupted then
        .cutShort
      else if result.finding = .disagreement then
        .failed
      else if result.completedStepCount = result.plannedStepCount then
        .passed
      else
        .running

@[evidence "A passing verdict requires every planned step to be complete."]
theorem passingRun
    (result : Result) (status : Status) (judged : verdict result status)
    (number : Nat) (scenario : String)
    : complete ⟨number, scenario, status, result.plannedStepCount, result.completedStepCount⟩ := by
  unfold verdict at judged
  subst status
  unfold complete
  dsimp
  repeat' split
  all_goals simp_all

@[evidence "Replay starts with zero completed steps and keeps the same script and run number."]
theorem replayStarts (number : Nat) (scenario : String) (planned : Nat)
    : progress.Allows .waiting .running ∧ startReplay ⟨number, scenario, .waiting, planned, 0⟩
      ⟨number, scenario, .running, planned, 0⟩ :=
  ⟨by decide, rfl, rfl, rfl⟩

@[evidence "If every planned step agrees with the model, the run passes."]
theorem allStepsAgree (number : Nat) (scenario : String) (planned : Nat)
    : progress.Allows .running .passed ∧ verdict ⟨planned, planned, .agreement⟩ .passed
      ∧ complete ⟨number, scenario, .passed, planned, planned⟩ := by
  have judged : verdict ⟨planned, planned, .agreement⟩ .passed := by simp [verdict]
  exact ⟨by decide, judged, passingRun _ _ judged number scenario⟩

@[evidence "A disagreement with the model fails the run, even on the last step."]
theorem disagreement (planned completed : Nat)
    : progress.Allows .running .failed ∧ verdict ⟨planned, completed, .disagreement⟩ .failed :=
  ⟨by decide, rfl⟩

@[evidence "An interruption without a known disagreement cuts the run short."]
theorem interrupted (planned completed : Nat)
    : progress.Allows .running .cutShort ∧ verdict ⟨planned, completed, .interrupted⟩ .cutShort :=
  ⟨by decide, rfl⟩

structure Budget where
  step : Nat
  scenarioRemaining : Nat
  runRemaining : Nat

@[rule "The step allowance must equal the least time remaining for the step, the scenario or the run."]
def timeAvailable (budget : Budget) (allowed : Nat) : Prop :=
  allowed = min budget.step (min budget.scenarioRemaining budget.runRemaining)

@[evidence "Even when no time remains, the runner respects all three time limits."]
theorem deadline (budget : Budget) (now : Nat)
    : timeAvailable budget
      ((Reglur.Limits.deadline { step := budget.step, runBy := some (now + budget.runRemaining) }
          now (now + budget.scenarioRemaining)).due
        - now) := by
  simp only [timeAvailable, Reglur.Limits.deadline]
  split <;> split <;> simp_all <;> omega

namespace Observations
chapter "What counts as agreement" where
  description := "The model specifies the expected response, announcements and observations. The driver reports the actual response, announcements and observations. A quick step omits slow observers. A thorough step includes them."

@[value]
structure Observation where
  observer : String
  value : String
deriving DecidableEq

@[value]
structure ExpectedOutcome where
  responses : List String
  announcements : List String
  observations : List Observation
deriving DecidableEq

@[value]
structure Report where
  responses : List String
  announcements : Option (List String)
  observations : List Observation
deriving DecidableEq

@[rule "Even if actions finish out of order, each actual response must match the expected response for its request."]
def responses (expected : ExpectedOutcome) (report : Report) : Prop :=
  report.responses = expected.responses

@[rule "If the driver reports announcements, they must match the expected announcements in content and order."]
def announcements (expected : ExpectedOutcome) (report : Report) : Prop :=
  ∀ supplied ∈ report.announcements.toList, supplied = expected.announcements

/--
Missing and null both mean unknown. An empty list confirms silence.
Still report a disagreement in a response or observation when announcements are unknown.
-/
@[rule "If announcements are unknown, the runner must report an incomplete comparison."]
def announcementComparison (reported : Option (List String)) (complete : Bool) : Prop :=
  complete = reported.isSome

#guard (rules_for% [announcementComparison]).permits none false
#guard (rules_for% [announcementComparison]).permits (some []) true

@[rule "For each requested observer, the driver must report the expected value exactly once. It must not report other observers."]
def observations (expected : ExpectedOutcome) (report : Report) : Prop :=
  (report.observations.map (·.observer)).Nodup
    ∧ (∀ view ∈ expected.observations, view ∈ report.observations)
    ∧ (∀ view ∈ report.observations, view ∈ expected.observations)

def agreement := rules_for% [responses, announcements, observations]

structure ObserverSelection where
  thorough : Bool
  slow : Bool

@[rule "Thorough steps must include all observers. Quick steps must include all observers except slow observers."]
def consult (step : ObserverSelection) (required : Bool) : Prop :=
  required = (step.thorough || !step.slow)

end Observations

namespace Concurrency
open Observations
chapter "Taking actions together" where
  description := "Several actions can form one step. At least one permitted action order must explain all reports from the driver, including later reports."

structure Replay where
  histories : List (List ExpectedOutcome)
  reports : List Report

def explains (reports : List Report) (history : List ExpectedOutcome) : Prop :=
  history.length = reports.length
    ∧ ∀ pair ∈ history.zip reports, agreement.permits pair.1 pair.2 = true

instance (reports : List Report) (history : List ExpectedOutcome)
    : Decidable (explains reports history) := by
  unfold explains
  infer_instance

/--
If no single order explains the whole run, explanations for separate parts of the run are insufficient.
-/
@[rule "Reglur must retain exactly the candidate histories that explain all reports so far."]
def consistent (replay : Replay) (remaining : List (List ExpectedOutcome)) : Prop :=
  ∀ history ∈ replay.histories, history ∈ remaining ↔ explains replay.reports history

@[rule "Reglur must not add a history that the model did not allow."]
def possible (replay : Replay) (remaining : List (List ExpectedOutcome)) : Prop :=
  ∀ history ∈ remaining, history ∈ replay.histories

end Concurrency

namespace Identity
chapter "Names and identities" where
  description := "A handle lets an author refer to an object before the system under test names it. The author supplies an own name. Reglur distinguishes own names between runs."

structure Binding where
  kind : String
  handle : Nat
  name : String
deriving DecidableEq

@[invariant "Within each kind, a handle must always refer to the same name. Different handles of that kind must have different names."]
def distinct (bindings : List Binding) : Prop :=
  ∀ a ∈ bindings, ∀ b ∈ bindings, a.kind = b.kind → (a.handle = b.handle ↔ a.name = b.name)

@[transition "Once the system under test names a handle, Reglur must retain the binding for the rest of the script."]
def retained (before after : List Binding) : Prop := ∀ binding ∈ before, binding ∈ after

end Identity
end ReglurSpec.Execution
