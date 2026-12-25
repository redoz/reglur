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

end ReglurSpec.Decisions
