import ReglurSpec.Domain

/-!
# Combining requirements for a decision

A possible answer has to satisfy every rule. An incomplete specification
leaves alternatives open. A contradictory one leaves no answer at all.
-/

namespace ReglurSpec.Decisions

chapter "Combining rules"

-- Two deliberately incompatible requirements for the same question.
@[rule "Include the chapter"]
def includeIt (_ : Unit) (included : Bool) : Prop := included = true

@[rule "Omit the chapter"]
def omitIt (_ : Unit) (included : Bool) : Prop := included = false

def answers := [true, false]

example : (rules_for% [includeIt]).resolve () answers = .unique true := by decide
example : (rules_for% [omitIt]).resolve () answers = .unique false := by decide
example : (rules_for% [includeIt, omitIt]).resolve () answers =
    .conflict := by decide
example : (rules_for% [omitIt, includeIt]).resolve () answers =
    .conflict := by decide
example : (Reglur.Rules.empty : Reglur.Rules Unit Bool).resolve () answers =
    .ambiguous := by decide

end ReglurSpec.Decisions
