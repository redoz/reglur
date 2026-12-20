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

/-- Place one global illustrates [names] after scenario "Title" in the attribute list. Require a nonempty list. Resolve each identifier at the attribute and reject a target that is not already a rule or law. At assembly reject targets outside the book namespace. Keep order and repetitions in the catalog. Executing a relevant step alone does not establish an illustration link. -/
@[rule "An example illustrates the requirements its author names"]
def illustration (sources : Sources) (links : Links) : Prop :=
  links.illustration = true ↔ sources.requirement ∈ sources.illustrated

@[rule "Link a selected check to the declaration it executes, even if another requirement has the same title"]
def selection (sources : Sources) (links : Links) : Prop :=
  links.check = true ↔ sources.requirement ∈ sources.checked

/-- Put @[evidence "Title"] on a theorem before assembling the book. Follow universal conclusions, local let bindings and both sides of conjunctions. Do not follow hypotheses, negations, disjunctions or proof terms. Permit only propext, Classical.choice and Quot.sound as axioms. Read the statement for its assumptions. -/
@[rule "A proof must conclude the requirement. Using it as an assumption is not enough."]
def conclusion (sources : Sources) (links : Links) : Prop :=
  links.proof = true ↔ sources.requirement ∈ sources.concluded

inductive Claim where
  | requirement (name : Lean.Name)
  | implication (assumption result : Claim)
  | both (left right : Claim)
  | other

def Claim.targets : Claim → List Lean.Name
  | .requirement name => [name]
  | .implication _ result => result.targets
  | .both left right => left.targets ++ right.targets
  | .other => []

@[rule "Publish each conclusion in order, including repeated requirements. Omit a proof with no conclusion in this book."]
def publishedProof (input : Lean.Name × Claim) (targets : Option (List Lean.Name)) : Prop :=
  let localNames := input.2.targets.filter (input.1.isPrefixOf ·)
  targets = if localNames.isEmpty then none else some localNames

run_meta do
  Lean.addDocStringCore ``publishedProof ("Give a theorem one global evidence annotation with a nonblank literal title. At the attribute inspect the theorem type. Ignore metadata, substitute local lets and follow the result of every universal binder, including implication. Traverse And left to right. Otherwise take only a direct application headed by an already tagged requirement. Do not unfold aliases or search inside other connectives, including equivalence. Reject a theorem with no such conclusion before checking its transitive axiom dependencies.\n\n" ++
    "At assembly include proofs declared under this book and retain their in-book conclusions. In Scale the proof concludes inRange, rises and inRange again. The example illustrates exactWeight and rises. Its two executable checks come from rises and inRange, in that order.\n\n```lean\n" ++
    (include_str "../cleanroom/declarations/Scale.lean").trimAscii.toString ++ "\n```")

def rules := rules_for% [illustration, selection, conclusion]

#guard rules.permits ⟨`A, [`A], [`B], []⟩ ⟨true, false, false⟩
#guard !rules.permits ⟨`A, [], [`A], []⟩ ⟨true, true, true⟩

end ReglurSpec.Evidence
