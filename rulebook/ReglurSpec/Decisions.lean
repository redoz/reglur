import ReglurSpec.Domain

/-!
# Combining requirements for a decision

A possible answer has to satisfy every rule. An incomplete specification
leaves alternatives open. A contradictory one leaves no answer at all.
-/

namespace ReglurSpec.Decisions

@[rule "With no requirements, either answer is possible"]
def ambiguous (request : Resolve) (response : Response) : Prop :=
  request.requirements = [] → response = .ambiguous

@[rule "Include the chapter when at least one requirement calls for it and none opposes it"]
def inclusion (request : Resolve) (response : Response) : Prop :=
  .includeChapter ∈ request.requirements ∧ .omitChapter ∉ request.requirements →
    response = .includeChapter

@[rule "Omit the chapter when at least one requirement calls for omission and none opposes it"]
def omission (request : Resolve) (response : Response) : Prop :=
  .omitChapter ∈ request.requirements ∧ .includeChapter ∉ request.requirements →
    response = .omitChapter

@[rule "Report a conflict when one requirement says to include the chapter and another says to omit it"]
def conflict (request : Resolve) (response : Response) : Prop :=
  .includeChapter ∈ request.requirements ∧ .omitChapter ∈ request.requirements →
    response = .conflict

def rules := rules_for% [ambiguous, inclusion, omission, conflict]

/-- Determine the expected response without calling the resolver under test. -/
def Resolve.answer (request : Resolve) : Response :=
  match request.requirements with
  | [] => .ambiguous
  | .includeChapter :: rest => if .omitChapter ∈ rest then .conflict else .includeChapter
  | .omitChapter :: rest => if .includeChapter ∈ rest then .conflict else .omitChapter

theorem answer_is_forced (request : Resolve) (response : Response) :
    (ambiguous request response ∧ inclusion request response ∧
      omission request response ∧ conflict request response) ↔ response = request.answer := by
  rcases request with ⟨_ | ⟨_ | _, rest⟩⟩ <;>
    simp [ambiguous, inclusion, omission, conflict, Resolve.answer]
  all_goals split <;> simp_all

@[evidence "The expected response satisfies all four requirements for any list"]
theorem expectedResponse_correct (request : Resolve) :
    ambiguous request request.answer ∧ inclusion request request.answer ∧
    omission request request.answer ∧ conflict request request.answer :=
  (answer_is_forced request _).mpr rfl

end ReglurSpec.Decisions
