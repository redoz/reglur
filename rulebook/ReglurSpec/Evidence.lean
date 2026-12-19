import Reglur

namespace ReglurSpec.Evidence

chapter "Evidence" where
  description := "Follow a requirement to its examples, executable checks and proofs. A check can be selected before anyone has run it."

structure Sources where
  requirement : Lean.Name
  illustrated : List Lean.Name
  checked : List Lean.Name
  concluded : List Lean.Name

structure Links where
  illustration : Bool
  check : Bool
  proof : Bool

@[rule "An example illustrates the requirements its author names"]
def illustration (sources : Sources) (links : Links) : Prop :=
  links.illustration = true ↔ sources.requirement ∈ sources.illustrated

@[rule "Link a selected check to the declaration it executes, even if another requirement has the same title"]
def selection (sources : Sources) (links : Links) : Prop :=
  links.check = true ↔ sources.requirement ∈ sources.checked

/-- Read the theorem for its assumptions and the cases it covers. -/
@[rule "A proof must conclude the requirement. Using it as an assumption is not enough."]
def conclusion (sources : Sources) (links : Links) : Prop :=
  links.proof = true ↔ sources.requirement ∈ sources.concluded

def rules := rules_for% [illustration, selection, conclusion]

#guard rules.permits ⟨`A, [`A], [`B], []⟩ ⟨true, false, false⟩
#guard !rules.permits ⟨`A, [], [`A], []⟩ ⟨true, true, true⟩

end ReglurSpec.Evidence
