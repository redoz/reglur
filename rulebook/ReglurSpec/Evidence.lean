import ReglurSpec.Domain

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

inductive Finding where
  | kept | broken | unreadable | incomplete
deriving DecidableEq, Lean.ToJson

structure Observations where
  inspections : Nat
  driver : List Finding

private def responses : List Response :=
  [.accepted, .rejected, .includeChapter, .omitChapter, .conflict, .ambiguous,
   .htmlReport, .typstSource, .scenarioPassed, .scenarioFailed, .lawKept, .lawBroken]

def constrainsResponse (permits : Response → Bool) : Bool :=
  responses.any fun response => !permits response

theorem constrainsResponse_iff (permits : Response → Bool) :
    constrainsResponse permits ↔ ∃ response, permits response = false := by
  have complete (response : Response) : response ∈ responses := by cases response <;> decide
  simp [constrainsResponse, complete]

#guard !constrainsResponse (fun _ => true)
#guard constrainsResponse (· == .scenarioFailed)

/-- Count each requirement once per kind of evidence. A failed comparison
still identifies an exercised requirement. An unused selection, an illustration,
a model calculation and a proof supply no observation of the system under test.

For each input in Reglur's own book, skip a rule if it permits every possible
response. For example, when the total is 5, only the rule for the correct total
constrains the response. A total of 2 tests the rule for an incorrect total. -/
@[rule "The audit must distinguish checks on generated output from readable checks on actual driver replies."]
def implementationEvidence (observed : Observations) (checked : Bool × Bool) : Prop :=
  checked = (decide (observed.inspections > 0),
    observed.driver.any fun result => result == .kept || result == .broken)

#guard (rules_for% [implementationEvidence]).permits ⟨0, []⟩ (false, false)
#guard (rules_for% [implementationEvidence]).permits ⟨2, [.incomplete, .unreadable]⟩ (true, false)
#guard (rules_for% [implementationEvidence]).permits ⟨0, [.broken]⟩ (false, true)
#guard (rules_for% [implementationEvidence]).permits ⟨1, [.kept, .kept]⟩ (true, true)

/-- Use the qualified declaration, even when two requirements have the same title.
Retain requirements without evidence and include each new requirement in this audit. -/
@[rule "The audit must list every published requirement exactly once in reading order."]
def inventory (published : List Lean.Name) (listed : List Lean.Name) : Prop :=
  listed = published ∧ listed.Nodup

#guard (rules_for% [inventory]).permits [`A.rule, `B.rule] [`A.rule, `B.rule]
#guard !(rules_for% [inventory]).permits [`A.rule, `B.rule] [`A.rule]
#guard !(rules_for% [inventory]).permits [`A.rule, `A.rule] [`A.rule, `A.rule]

structure Trace where
  run : String
  scenario : String
  step : Nat
  check : String
  expected : String
  actual : String
  result : Finding
deriving DecidableEq

/-- In the self-rulebook, the driver checks the written scripts in order.
Show “Expected response” on the left and “Actual response” on the right.
Mark differences independently of the check's outcome. A law can hold even
when the responses differ. -/
@[rule "Each driver result must identify its run, scenario, step and selected check. Show both responses and the outcome."]
def trace (observed : Trace) (published : Trace) : Prop :=
  published = observed

def responseColumns (observed : Trace) : List String × Bool :=
  (["Expected response", "Actual response"], observed.expected != observed.actual)

#guard responseColumns ⟨"run", "S02", 1, "C14", "passed", "passed", .kept⟩ ==
  (["Expected response", "Actual response"], false)
#guard responseColumns ⟨"run", "S07", 1, "C10", "conflict", "included", .kept⟩ ==
  (["Expected response", "Actual response"], true)

abbrev Coverage := List Lean.Name × List Lean.Name

/-- A new check on a different requirement cannot replace a lost check.
Track output inspections and driver evaluations independently. -/
@[rule "The audit must report each requirement that lost a previously recorded kind of implementation evidence."]
def lostEvidence (input : Coverage × Coverage) (lost : Coverage) : Prop :=
  let (previous, current) := input
  lost = (previous.1.filter (!current.1.contains ·), previous.2.filter (!current.2.contains ·))

#guard (rules_for% [lostEvidence]).permits (([`A], [`B]), ([`B], [`A])) ([`A], [`B])
#guard !(rules_for% [lostEvidence]).permits (([`A], []), ([`C], [])) ([], [])

/-- Keep the book's layout, chapter navigation, theme and numbering in the audit.
Use “Illustrated by”, “Checked by” and “Proved by” in both files. Show model checks
separately from driver results. A standalone book must remain usable without an audit. -/
@[rule "When an audit accompanies the book, each requirement must link to its audit entry and back."]
def auditLinks (number : String) (links : String × String) : Prop :=
  links = ("audit.html#" ++ number, "index.html#" ++ number)

#guard (rules_for% [auditLinks]).permits "L02" ("audit.html#L02", "index.html#L02")
#guard !(rules_for% [auditLinks]).permits "L02" ("audit.html#L02", "index.html#R02")

def headings (links : Links) : List String :=
  [if links.illustration then some "Illustrated by" else none,
   if links.check then some "Checked by" else none,
   if links.proof then some "Proved by" else none].filterMap id

#guard headings ⟨true, false, true⟩ == ["Illustrated by", "Proved by"]

end ReglurSpec.Evidence
