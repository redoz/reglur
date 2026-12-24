import Reglur

namespace ReglurSpec.Evidence

chapter "Evidence" where
  description := "A requirement states intended behaviour. A scenario illustrates a case. A check can run against the model or the system under test. A proof establishes its conclusion in Lean under the stated assumptions. Only a driver run records what the system under test did."

structure Sources where
  requirement : Lean.Name
  illustrated : List Lean.Name
  checked : List Lean.Name
  concluded : List Lean.Name

structure Links where
  illustration : Bool
  check : Bool
  proof : Bool

/-- In the attribute list, place one global illustrates [names] after scenario "Title". Supply at least one name. Resolve each identifier at the attribute. If the target is not already a rule or law, reject it. At assembly, reject targets outside the book namespace. Preserve order and repetitions in the catalog. Executing a relevant step alone does not establish an illustration link. -/
@[rule "A scenario illustrates exactly the requirements its author names."]
def illustration (sources : Sources) (links : Links) : Prop :=
  links.illustration = true ↔ sources.requirement ∈ sources.illustrated

@[rule "Even if titles match, Reglur must link each selected check to the declaration it executes."]
def selection (sources : Sources) (links : Links) : Prop :=
  links.check = true ↔ sources.requirement ∈ sources.checked

/-- Before assembly, put @[evidence "Title"] on a theorem. Follow universal conclusions, local let bindings and both sides of conjunctions. Do not follow hypotheses, negations, disjunctions or proof terms. Permit only propext, Classical.choice and Quot.sound as axioms. Read the theorem statement to identify its assumptions. -/
@[rule "A proof must conclude the requirement. An assumption alone does not establish it."]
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

@[rule "Reglur must publish conclusions in order, including repetitions. If a proof concludes no requirement in this book, Reglur must omit it."]
def publishedProof (input : Lean.Name × Claim) (targets : Option (List Lean.Name)) : Prop :=
  let localNames := input.2.targets.filter (input.1.isPrefixOf ·)
  targets = if localNames.isEmpty then none else some localNames

run_meta do
  Lean.addDocStringCore ``publishedProof ("Give a theorem one global evidence annotation with a nonblank literal title. At the attribute, inspect the theorem type. Ignore metadata. Substitute local let bindings. Follow the result of every universal binder, including implication. Traverse And from left to right. Otherwise, accept only a direct application whose head is an already tagged requirement. Do not unfold aliases. Do not search inside other connectives, including equivalence. If the theorem has no such conclusion, reject it before checking its transitive axiom dependencies.\n\n" ++
    "At assembly, consider proofs declared under this book. Keep only their conclusions about requirements in this book. In Scale, the proof concludes inRange, rises and inRange again. The example illustrates exactWeight and rises. Its two executable checks come from rises and inRange, in that order.\n\n```lean\n" ++
    (include_str "../cleanroom/declarations/Scale.lean").trimAscii.toString ++ "\n```")

def rules := rules_for% [illustration, selection, conclusion]

/-- In the reading edition, distinguish a missing link from a failed check.
Build checks and compatibility exercises can also supply evidence outside this book. -/
@[rule "If a requirement has no linked scenario, check or proof, the expanded requirement must say so."]
def missingLinks (links : Links) (notice : Bool) : Prop :=
  notice = !(links.illustration || links.check || links.proof)

#guard (rules_for% [missingLinks]).permits ⟨false, false, false⟩ true
#guard (rules_for% [missingLinks]).permits ⟨false, true, false⟩ false

#guard rules.permits ⟨`A, [`A], [`B], []⟩ ⟨true, false, false⟩
#guard !rules.permits ⟨`A, [], [`A], []⟩ ⟨true, true, true⟩

end ReglurSpec.Evidence
