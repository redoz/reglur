import Reglur.Rules
import Reglur.Outcome

namespace Reglur

variable {Input Answer Model Returned : Type}

/--
An executable answer and a proof that the selected rules permit exactly
that answer for every input. Only the fields of `Answer` are covered.
-/
structure Decision (rules : Rules Input Answer) where
  determine : Input → Answer
  exact : ∀ input answer, rules.permits input answer = true ↔ answer = determine input

namespace Decision
variable {rules : Rules Input Answer} (decision : Decision rules)

theorem sound (input : Input) : rules.permits input (decision.determine input) = true :=
  (decision.exact input _).mpr rfl

theorem unique (input : Input) (answer : Answer) (allowed : rules.permits input answer = true)
    : answer = decision.determine input :=
  (decision.exact input answer).mp allowed

end Decision

/-- The author chooses to keep the model unchanged and send no announcements. -/
def Decision.readOnly
    {rules : Rules Input Returned} (decision : Decision rules) (model : Model) (input : Input)
    : Outcome Model Returned Silent :=
  ⟨decision.determine input, [], model⟩

/-- In a silent book an effect on the entire model is the full outcome. -/
def Effect.outcome (effect : Effect Model Returned) : Outcome Model Returned Silent :=
  ⟨effect.returned, [], effect.after⟩

theorem Decision.silentExact
    {rules : Rules Input (Effect Model Returned)} (decision : Decision rules)
    (input : Input) (out : Outcome Model Returned Silent)
    : rules.permits input ⟨out.returned, out.model⟩ = true
      ↔ out = (decision.determine input).outcome := by
  rw [decision.exact]
  obtain ⟨returned, _ | ⟨notice, _⟩, model⟩ := out
  · cases decision.determine input
    simp [Effect.outcome]
  · cases notice

namespace Rules

/-- Two witnesses suffice for ambiguity. Excluding all alternatives needs a proof of coverage. -/
inductive Coverage (answers : List Answer) where
  | exhaustive (covers : ∀ answer, answer ∈ answers)
  | sample

/--
Explain a decision for a concrete input. Lean can usually establish coverage
by cases for an enumeration. With a sample, one answer or none is inconclusive.
-/
def diagnose
    [DecidableEq Answer] [Repr Answer]
    (rules : Rules Input Answer) (input : Input)
    (answers : List Answer)
    (coverage : Coverage answers := by
      first | apply Reglur.Rules.Coverage.exhaustive; intro a; cases a <;> decide | exact .sample)
    : String :=
  let candidates := answers.eraseDups
  let rejected := fun answer =>
    let failed := rules.requirements.filter (! ·.permits input answer)
    let names := failed.map fun rule => rule.name.toString
    s!"{repr answer} excluded by {String.intercalate ", " names}"
  match candidates.filter (rules.permits input), coverage with
  | a :: b :: _, _ => s!"Ambiguous: both {repr a} and {repr b} are permitted."
  | [a], .exhaustive _ => s!"Only {repr a} is permitted."
  | [a], .sample => s!"In this sample only {repr a} fits. Other answers may be possible."
  | [], scope =>
    let reason :=
      match scope with
      | .exhaustive _ => "Conflict: no answer is permitted."
      | .sample => "No answer in this sample fits. Other answers may be possible."
    String.intercalate "\n" (reason :: candidates.map rejected)

end Rules
end Reglur
