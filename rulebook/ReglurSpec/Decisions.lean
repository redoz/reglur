import ReglurSpec.Domain

/-!
# Combining requirements for a decision

A possible answer has to satisfy every rule. An incomplete specification
leaves alternatives open. A contradictory one leaves no answer at all.
-/

namespace ReglurSpec.Decisions

section Resolution
variable (request : Resolve) (response : Response)

@[rule "If no requirement applies, the resolver must report an ambiguous decision."]
def ambiguous : Prop := request.requirements = [] → response = .ambiguous

@[rule "If at least one requirement specifies inclusion and none specifies omission, the resolver must include the chapter."]
def inclusion : Prop :=
  .includeChapter ∈ request.requirements ∧ .omitChapter ∉ request.requirements
    → response = .includeChapter

@[rule "If at least one requirement specifies omission and none specifies inclusion, the resolver must omit the chapter."]
def omission : Prop :=
  .omitChapter ∈ request.requirements ∧ .includeChapter ∉ request.requirements
    → response = .omitChapter

@[rule "If one requirement includes the chapter and another omits it, the resolver must report a conflict."]
def conflict : Prop :=
  .includeChapter ∈ request.requirements ∧ .omitChapter ∈ request.requirements
    → response = .conflict

end Resolution

def rules := rules_for% [ambiguous, inclusion, omission, conflict]

/-- Determine the expected response without calling the resolver under test. -/
def Resolve.answer (request : Resolve) : Response :=
  match request.requirements with
  | [] => .ambiguous
  | .includeChapter :: rest => if .omitChapter ∈ rest then .conflict else .includeChapter
  | .omitChapter :: rest => if .includeChapter ∈ rest then .conflict else .omitChapter

@[evidence "For every list of chapter requirements, the four rules permit exactly one response."]
theorem answer_is_forced (request : Resolve) (response : Response)
    : (ambiguous request response ∧ inclusion request response ∧ omission request response
        ∧ conflict request response)
      ↔ response = request.answer := by
  unfold ambiguous inclusion omission conflict Resolve.answer
  cases request.requirements with
  | nil => simp
  | cons first rest =>
    cases first
    · by_cases opposed : .omitChapter ∈ rest <;> simp [opposed]
    · by_cases opposed : .includeChapter ∈ rest <;> simp [opposed]

@[evidence "For every list of requirements, the expected response satisfies all four decision rules."]
theorem expectedResponse_correct (request : Resolve)
    : ambiguous request request.answer ∧ inclusion request request.answer
      ∧ omission request request.answer ∧ conflict request request.answer :=
  (answer_is_forced request _).mpr rfl

/-! ## When the rules determine an answer -/

/--
For every input and every candidate, prove both directions. The decision must
give a permitted answer and every permitted answer must equal the one it gives.
The answer may include a new state and announcements. An observation of part
of a state cannot determine the rest of it.
-/
@[rule "A decision must give exactly the answer permitted by all the selected rules together."]
def exactAnswer (permitted : Response → Prop) (answer : Response) : Prop :=
  ∀ candidate, permitted candidate ↔ candidate = answer

@[evidence "For any certified response decision, every permitted reply equals the computed reply and vice versa."]
theorem certified
    {Input : Type} {selection : Reglur.Rules Input Response}
    (d : Reglur.Decision selection) (input : Input)
    : exactAnswer (fun r => selection.permits input r = true) (d.determine input) :=
  d.exact input

inductive Finding where
  | incomplete (first second : Response)
  | contradictory
  | unsupported

/--
Two distinct answers establish a gap for one input. To establish a conflict,
exclude every answer for that input. Searching a few candidates can miss the
only solution. Leave the rules available for checking even when derivation fails.
-/
@[rule "Distinguish a missing decision or a conflict from a limit of the derivation procedure."]
def diagnosis (permitted : Response → Prop) (finding : Finding) : Prop :=
  match finding with
  | .incomplete a b => a ≠ b ∧ permitted a ∧ permitted b
  | .contradictory => ∀ a, ¬ permitted a
  | .unsupported => True

example : diagnosis (fun _ => True) (.incomplete .accepted .rejected) := by simp [diagnosis]

example : ¬ diagnosis (· = .accepted) (.incomplete .accepted .accepted) := by simp [diagnosis]

example : diagnosis (fun r => r = .accepted ∧ r = .rejected) .contradictory := by simp [diagnosis]

example : ¬ diagnosis (· = .accepted) .contradictory := by simp [diagnosis]

structure PublishedDecision where
  requirements : List Lean.Name
  modelProof : Bool
  selectedChecks : List Lean.Name
  actions : List Lean.Name
deriving DecidableEq

/--
In print and on screen, link a decision to its governing requirements by
declaration. Show which actions refer to it in their model, including
references through helpers. Explain the scope of the proof. Only checks of observations
from the system under test can add evidence about its behaviour.
-/
@[rule "Publishing a decision must preserve its requirements and model proof without changing which checks run."]
def published (declared : PublishedDecision) (entry : PublishedDecision) : Prop :=
  entry = declared ∧ entry.modelProof = true

#guard Id.run do
  let names := [``inclusion, ``omission]
  let expected : PublishedDecision := ⟨names, true, [], [``Resolve]⟩
  let permits := (rules_for% [published]).permits expected
  return permits expected && ! permits { expected with selectedChecks := names }
    && ! permits { expected with requirements := [``omission] }
    && ! permits { expected with actions := [] }

structure Observation where
  request : Option String
  before : List (String × String)
  answer : Option String

/--
Build the same input from the request and its named views in both the
model and an outside check. In an outside check use the reported views
and actual answer. A simultaneous group has no individual after-views.
Never fill a missing observation with a model prediction.
-/
@[rule "An action check needs the selected request, all required observations and a readable answer."]
def observedInput (selection : String × List String) (step : Observation) : Prop :=
  step.request = some selection.1 ∧ step.answer.isSome
    ∧ ∀ view ∈ selection.2, (step.before.lookup view).isSome

#guard Id.run do
  let check := (rules_for% [observedInput]).permits ("claim", ["register", "invitations"])
  let step : Observation :=
    ⟨some "claim", [("register", "free"), ("invitations", "issued")], some "taken"⟩
  return check step && ! check { step with before := step.before.take 1 }
    && ! check { step with request := none } && ! check { step with answer := none }

end ReglurSpec.Decisions
