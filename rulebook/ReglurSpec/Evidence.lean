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

/--
Name the rules, laws and use cases illustrated by a scenario in its `illustrates` field or in one global `illustrates [names]` after `scenario "Title"`. Reject other declarations, targets outside the book and goals absent from the edition. Preserve requirement order and repetitions in the catalog. A use case link does not imply a link to its requirements. Executing a relevant step alone does not establish an illustration link.
-/
@[rule "A scenario illustrates exactly the requirements its author names."]
def illustration (sources : Sources) (links : Links) : Prop :=
  links.illustration = true ↔ sources.requirement ∈ sources.illustrated

@[rule "Even if titles match, Reglur must link each selected check to the declaration it executes."]
def selection (sources : Sources) (links : Links) : Prop :=
  links.check = true ↔ sources.requirement ∈ sources.checked

/--
Before assembly, put @[evidence "Title"] on a theorem. Follow universal conclusions, local let bindings and both sides of conjunctions. Do not follow hypotheses, negations, disjunctions or proof terms. Permit only propext, Classical.choice and Quot.sound as axioms. Read the theorem statement to identify its assumptions.

For an executable decision, use `@[decision "Title"]`. Its proof establishes
all the selected requirements for the answer it computes. Verify that each
selected check is the proposition it names. Naming a rule in a different
check does not establish that rule.
-/
@[rule "A proof must conclude the requirement. An assumption alone does not establish it."]
def conclusion (sources : Sources) (links : Links) : Prop :=
  links.proof = true ↔ sources.requirement ∈ sources.concluded

inductive Claim where
  | requirement (name : Lean.Name)
  | determinedResponse (rules : List Lean.Name)
  | implication (assumption result : Claim)
  | both (left right : Claim)
  | other

def Claim.targets : Claim → List Lean.Name
  | .requirement name => [name]
  | .determinedResponse rules => rules
  | .implication _ result => result.targets
  | .both left right => left.targets ++ right.targets
  | .other => []

/--
Give a theorem one global evidence annotation with a nonblank literal title. At the attribute, inspect
the theorem type. Ignore metadata. Substitute local let bindings. Follow the result of every universal
binder, including implication. Traverse And from left to right. Otherwise, accept only a direct
application whose head is an already tagged requirement. Do not unfold aliases.

One form of equivalence establishes a complete decision. For every input and response,
the conjunction of rules on that input and response holds if and only if the response
equals an answer independent of the response. The reverse implication proves each rule
for that answer. The forward implication excludes every other response. Require an
enumeration with at least two responses and no extra hypotheses. Do not search inside
other equivalences. If the theorem has no such conclusion, reject it before
checking its transitive axiom dependencies.

At assembly, consider proofs declared under this book. Keep only their conclusions about requirements in
this book.

In the banking rulebook, `transfer_conserves_money` proves that a transfer preserves the total balance.
The proof covers refusals as well as successful transfers.
-/
@[rule "Reglur must publish conclusions in order, including repetitions. If a proof concludes no requirement in this book, Reglur must omit it."]
def publishedProof (input : Lean.Name × Claim) (targets : Option (List Lean.Name)) : Prop :=
  let localNames := input.2.targets.filter (input.1.isPrefixOf ·)
  targets = if localNames.isEmpty then none else some localNames

def rules := rules_for% [illustration, selection, conclusion]

/--
In the reading edition, distinguish a missing link from a failed check.
Build checks and compatibility exercises can also supply evidence outside this book.
-/
@[rule "If a requirement has no linked scenario, check or proof, the expanded requirement must say so."]
def missingLinks (links : Links) (notice : Bool) : Prop :=
  notice = !(links.illustration || links.check || links.proof)

#guard (rules_for% [missingLinks]).permits ⟨false, false, false⟩ true
#guard (rules_for% [missingLinks]).permits ⟨false, true, false⟩ false

#guard rules.permits ⟨`A, [`A], [`B], []⟩ ⟨true, false, false⟩
#guard ! rules.permits ⟨`A, [], [`A], []⟩ ⟨true, true, true⟩

inductive Finding where
  | kept
  | broken
  | unreadable
  | incomplete
deriving DecidableEq, Lean.ToJson

structure Observations where
  inspections : Nat
  driver : List Finding

private def responses : List Response := [
  .accepted, .rejected, .includeChapter, .omitChapter, .conflict, .ambiguous,
  .htmlReport, .typstSource, .scenarioPassed, .scenarioFailed, .lawKept, .lawBroken
]

def constrainsResponse (permits : Response → Bool) : Bool :=
  responses.any fun response => ! permits response

theorem constrainsResponse_iff (permits : Response → Bool)
    : constrainsResponse permits ↔ ∃ response, permits response = false := by
  have complete (response : Response) : response ∈ responses := by cases response <;> decide
  simp [constrainsResponse, complete]

#guard ! constrainsResponse (fun _ => true)
#guard constrainsResponse (· == .scenarioFailed)

/--
Count each requirement once per kind of evidence. A failed comparison
still identifies an exercised requirement. An unused selection, an illustration,
a model calculation and a proof supply no observation of the system under test.

For each input in Reglur's own book, skip a rule if it permits every possible
response. For example, when the total is 5, only the rule for the correct total
constrains the response. A total of 2 tests the rule for an incorrect total.
-/
@[rule "The audit must distinguish checks on generated output from readable checks on actual driver replies."]
def implementationEvidence (observed : Observations) (checked : Bool × Bool) : Prop :=
  checked
    = (
      decide (observed.inspections > 0),
      observed.driver.any fun result => result == .kept || result == .broken
    )

#guard (rules_for% [implementationEvidence]).permits ⟨0, []⟩ (false, false)
#guard (rules_for% [implementationEvidence]).permits ⟨2, [.incomplete, .unreadable]⟩ (true, false)
#guard (rules_for% [implementationEvidence]).permits ⟨0, [.broken]⟩ (false, true)
#guard (rules_for% [implementationEvidence]).permits ⟨1, [.kept, .kept]⟩ (true, true)

/--
Use the qualified declaration, even when two requirements have the same title.
Retain requirements without evidence and include each new requirement in this audit.
-/
@[rule "The audit must list every published requirement exactly once in reading order."]
def inventory (published : List Lean.Name) (listed : List Lean.Name) : Prop :=
  listed = published ∧ listed.Nodup

#guard (rules_for% [inventory]).permits [`A.rule, `B.rule] [`A.rule, `B.rule]
#guard ! (rules_for% [inventory]).permits [`A.rule, `B.rule] [`A.rule]
#guard ! (rules_for% [inventory]).permits [`A.rule, `A.rule] [`A.rule, `A.rule]

structure Trace where
  run : String
  scenario : String
  step : Nat
  check : String
  expected : String
  actual : String
  result : Finding
deriving DecidableEq

/--
In the self-rulebook, the driver checks the written scripts in order.
Show “Expected response” on the left and “Actual response” on the right.
Mark differences independently of the check's outcome. A law can hold even
when the responses differ.
-/
@[rule "Each driver result must identify its run, scenario, step and selected check. Show both responses and the outcome."]
def trace (observed : Trace) (published : Trace) : Prop := published = observed

def responseColumns (observed : Trace) : List String × Bool :=
  (["Expected response", "Actual response"], observed.expected != observed.actual)

#guard responseColumns ⟨"run", "S02", 1, "C14", "passed", "passed", .kept⟩
  == (["Expected response", "Actual response"], false)
#guard responseColumns ⟨"run", "S07", 1, "C10", "conflict", "included", .kept⟩
  == (["Expected response", "Actual response"], true)

abbrev Coverage := List Lean.Name × List Lean.Name

/--
A new check on a different requirement cannot replace a lost check.
Track output inspections and driver evaluations independently.
-/
@[rule "The audit must report each requirement that lost a previously recorded kind of implementation evidence."]
def lostEvidence (input : Coverage × Coverage) (lost : Coverage) : Prop :=
  let (previous, current) := input
  lost = (previous.1.filter (! current.1.contains ·), previous.2.filter (! current.2.contains ·))

#guard (rules_for% [lostEvidence]).permits (([`A], [`B]), ([`B], [`A])) ([`A], [`B])
#guard ! (rules_for% [lostEvidence]).permits (([`A], []), ([`C], [])) ([], [])

/--
Keep the book's layout, chapter navigation, theme and numbering in the audit.
Use “Illustrated by”, “Checked by” and “Proved by” in both files. Show model checks
separately from driver results. A standalone book must remain usable without an audit.
-/
@[rule "When an audit accompanies the book, each requirement must link to its audit entry and back."]
def auditLinks (number : String) (links : String × String) : Prop :=
  links = ("audit.html#" ++ number, "index.html#" ++ number)

#guard (rules_for% [auditLinks]).permits "L02" ("audit.html#L02", "index.html#L02")
#guard ! (rules_for% [auditLinks]).permits "L02" ("audit.html#L02", "index.html#R02")

def headings (links : Links) : List String :=
  [
    if links.illustration then some "Illustrated by" else none,
    if links.check then some "Checked by" else none,
    if links.proof then some "Proved by" else none
  ].filterMap id

#guard headings ⟨true, false, true⟩ == ["Illustrated by", "Proved by"]

inductive Case where
  | written (declaration : Lean.Name)
  | generated (seed : Nat)
deriving DecidableEq

/--
Select before execution. Preserve the original positions in the complete book.
The same case can have different observations in the comparison and law runs.
-/
@[rule "An exact selection must keep only the requested case, with its original number."]
def exactCase (input : Case × List Case) (selected : List (Case × Nat)) : Prop :=
  selected = (input.2.zipIdx 1).filter (·.1 == input.1)

#guard (rules_for% [exactCase]).permits
  (.generated 1, [.written `one, .generated 0, .generated 1, .generated 10]) [(.generated 1, 3)]

structure Observation where
  run : String
  step : Nat
  actions : List String
  responses : List String
  announcements : Option (List String)
  initial : Bool
  before : List (String × String)
  after : List (String × String)
deriving DecidableEq

/--
At the first step, the initial view comes from the model. Thereafter use exactly
the preceding report, even after setup. A simultaneous group has one final view.
Keep the ordered inputs, responses and announcements. Unknown announcements differ
from an empty list. A prediction from a separate run cannot supply an observation.
-/
@[rule "Every check at a step must refer to the same observation, including the views before and after the step."]
def observedStep (observed : Observation) (published : List Observation) : Prop :=
  published.all (· == observed)

private def callbacks : Observation :=
  ⟨"law", 2, ["run"], ["passed"], some [], false, [("order", "[]")], [("order", "[2,3,1]")]⟩

#guard (rules_for% [observedStep]).permits callbacks [callbacks, callbacks]
#guard ! (rules_for% [observedStep]).permits callbacks
  [{ callbacks with after := [("order", "[3,2,1]")] }]

inductive Visit where
  | notSelected
  | notReached
  | inapplicable
  | evaluated (result : Finding)
deriving DecidableEq

/--
The first violation or read error ends the visit. Later checks have no result.
Neither an interrupted step nor an unstarted script establishes inapplicability.
-/
@[rule "The audit must distinguish excluded checks, checks that execution did not reach and checks that did not apply."]
def visit (input : Bool × Option (Option Finding)) (result : Visit) : Prop :=
  result
    = if !input.1 then
        .notSelected
      else
        match input.2 with
        | none => .notReached
        | some none => .inapplicable
        | some (some finding) => .evaluated finding

#guard (rules_for% [visit]).permits (true, none) .notReached
#guard (rules_for% [visit]).permits (true, some none) .inapplicable

/--
A mismatch or broken law survives later interruptions, unused checks and shutdown errors.
An exact comparison and an independent law evaluation each start the case afresh.
-/
@[rule "A disagreement takes precedence over incomplete work in either run."]
def combinedStatus (runs : List Nat) (status : Nat) : Prop :=
  status
    = if runs.contains 1 then
        1
      else if runs.contains 2 then
        2
      else
        0

#guard (rules_for% [combinedStatus]).permits [2, 1, 2] 1
#guard (rules_for% [combinedStatus]).permits [0, 2] 2

abbrev RecordedSteps := List (List String × Bool)

/--
Save logical inputs before binding names. Start a new run and resolve handles again.
Reject incompatible vocabularies and invalid scripts before starting a driver.
Replaying the same requests cannot force the same winner in a race.
-/
@[rule "Replay must preserve the recorded steps, simultaneous groups and observer settings, even when the generator changes."]
def replay (recording : RecordedSteps) (steps : RecordedSteps) : Prop := steps = recording

#guard ! (rules_for% [replay]).permits [(["a", "b"], false)] [(["a"], false), (["b"], false)]

inductive Disagreement where
  | violation (law : String)
  | mismatch (channel : String) (observer : Option String)
deriving DecidableEq

structure Reproducer where
  steps : RecordedSteps
  failure : Disagreement
deriving DecidableEq

/--
Use `replay FILE --reduce` on a recorded disagreement. First reproduce the
original failure in every requested replay. Then try removing complete steps
before it, starting each trial from scratch. Restart after a successful deletion.
Stop when a pass removes nothing. Print a scenario for the remaining requests.
Keep the original recording intact.

An interruption, an earlier failure and a different disagreement are all
unsuccessful trials. The result is one observed execution. A different
schedule may give another result.
-/
@[rule "A shorter reproducer must preserve the failing step, the order and grouping of retained requests, and the same law or mismatch channel and observer."]
def reduction (original candidate : Reproducer) : Prop :=
  candidate.steps.length < original.steps.length ∧ candidate.steps ≠ []
    ∧ candidate.steps.getLast? = original.steps.getLast? ∧ candidate.steps.Sublist original.steps
    ∧ candidate.failure = original.failure

private def raceFailure : Reproducer :=
  ⟨[(["prepare"], true), (["A", "B"], false)], .mismatch "view" (some "orders")⟩

#guard
  (rules_for% [reduction]).permits raceFailure { raceFailure with steps := [(["A", "B"], false)] }
#guard ! (rules_for% [reduction]).permits raceFailure { raceFailure with steps := [(["B"], false)] }
#guard ! (rules_for% [reduction]).permits raceFailure
  ⟨[(["A", "B"], false)], .mismatch "view" (some "payments")⟩
#guard ! (rules_for% [reduction]).permits { raceFailure with failure := .violation "oneWinner" }
  ⟨[(["A", "B"], false)], .violation "capacity"⟩

structure Implementation where
  revision : Option String
  dependencyDigest : Option String
deriving DecidableEq

/--
For audit and replay, the caller may supply `--implementation-revision` and
`--dependency-digest` independently. Reject blank values. The caller computes
the digest over the driver and its dependencies. Publish both supplied values
with the audit and preserve them in each recording. Keep the revision of the
system under test separate from Reglur’s revision.
-/
@[rule "An audit must identify the system under test with exactly the revision and dependency digest the caller supplied."]
def implementationIdentity (supplied recorded : Implementation) : Prop := recorded = supplied

structure ReplayRequest where
  recorded : Implementation
  current : Implementation
  sameBuild : Bool
  compatibleVocabulary : Bool
  againstCurrent : Bool

@[rule "Replay requires a compatible vocabulary. Unless the caller requests a regression check, the book, driver, implementation revision, and dependency digest must match the recording."]
def compatibleEdition (request : ReplayRequest) (allowed : Bool) : Prop :=
  allowed
    = (request.compatibleVocabulary
      && (request.againstCurrent || (request.sameBuild && request.recorded == request.current)))

private def changedDependencies : ReplayRequest :=
  ⟨⟨some "r1", some "a"⟩, ⟨some "r1", some "b"⟩, true, true, false⟩

#guard (rules_for% [compatibleEdition]).permits changedDependencies false
#guard (rules_for% [compatibleEdition]).permits { changedDependencies with againstCurrent := true }
  true
#guard (rules_for% [compatibleEdition]).permits
  { changedDependencies with againstCurrent := true, compatibleVocabulary := false } false

structure Obligation where
  observer : Lean.Name
  declaration : Lean.Name
  direction : Option Bool
deriving DecidableEq

/--
Use the key projection, relationship or lifecycle as declared. The two
directions of a relationship are distinct even for a self-reference.
These obligations do not add requirements to the book.
-/
@[rule "A generated check must identify its observer, declaration and, for a relationship, the direction checked."]
def generatedCheck (origin reported : Obligation) : Prop := reported = origin

#guard ! (rules_for% [generatedCheck]).permits ⟨`orders, `belongsTo, some true⟩
  ⟨`orders, `belongsTo, some false⟩

/--
This policy is optional. Exclude fixtures and simultaneous groups. A global
invariant alone cannot tell us whether the requested action was checked.
-/
@[rule "An action has a specific check only if a check selected for that action produced a readable result."]
def specificCheck (findings : List (Bool × Finding)) (covered : Bool) : Prop :=
  covered
    = findings.any fun (specific, result) => specific && (result == .kept || result == .broken)

#guard (rules_for% [specificCheck]).permits [(false, .kept), (true, .unreadable)] false
#guard (rules_for% [specificCheck]).permits [(true, .broken)] true

/--
Show the group checks separately in the audit. `--require-group` makes missing
coverage an incomplete audit. A readable violation still takes precedence.
`--require-specific` continues to apply only to individual business requests.
-/
@[rule "Only a readable check bound to the simultaneous requests can establish group coverage."]
def groupCoverage (findings : List (String × Bool × Finding)) (checks : List String) : Prop :=
  checks
    = findings.filterMap fun (key, group, result) =>
      if group && (result == .kept || result == .broken) then some key else none

#guard (rules_for% [groupCoverage]).permits
  [("invariant", false, .kept), ("winner", true, .broken), ("order", true, .unreadable)] ["winner"]

structure Scope where
  planned : Nat
  visited : Nat
  results : List Finding

/--
Count business steps, including groups. A visit with no result means that
the check did not apply. An empty scope supplies no such evidence.
-/
@[rule "Only a complete set of visits without a result can show that a check never applied."]
def neverApplied (scope : Scope) (reported : Bool) : Prop :=
  reported = (scope.planned != 0 && scope.visited == scope.planned && scope.results.isEmpty)

#guard ! (rules_for% [neverApplied]).permits ⟨3, 2, []⟩ true
#guard (rules_for% [neverApplied]).permits ⟨3, 3, []⟩ true

/--
The private recording retains the original inputs. When exporting a
redacted edition, also omit free text from driver errors and action descriptions.
They can repeat values from the original message.
-/
@[rule "The audit must withhold each field that the author marks as private."]
def withheld (input : List String × List String) (visible : List String) : Prop :=
  visible = input.1.filter (! input.2.contains ·)

#guard (rules_for% [withheld]).permits (["name", "order"], ["name"]) ["order"]

inductive ReplayResult where
  | reproduced
  | different
  | intermittent
  | unavailable
deriving DecidableEq

/--
Compare the failing step and the check or comparison that failed.
An interrupted attempt cannot confirm or refute a previous failure.
-/
@[rule "If only some completed attempts reproduce a failure, Reglur must report an intermittent failure."]
def repeated (matchesFailure : List Bool) (outcome : ReplayResult) : Prop :=
  outcome
    = match matchesFailure.eraseDups with
      | [] => .unavailable
      | [true] => .reproduced
      | [false] => .different
      | _ => .intermittent

#guard (rules_for% [repeated]).permits [false, true] .intermittent
#guard (rules_for% [repeated]).permits [] .unavailable

/--
A record must follow the preceding record and pass its integrity check.
Stop at the first unreadable record. A missing completion record leaves the
valid prefix available for diagnosis.
-/
@[rule "Only a complete sequence of valid records can establish a finished run."]
def journal (input : List Bool × Option Nat) (recovered : Nat × Bool) : Prop :=
  let valid := (input.1.takeWhile id).length
  recovered = (valid, valid == input.1.length && input.2 == some valid)

#guard (rules_for% [journal]).permits ([true, false, true], some 3) (1, false)
#guard (rules_for% [journal]).permits ([true, true], none) (2, false)
#guard (rules_for% [journal]).permits ([true, true], some 2) (2, true)

/--
Authors can bind a single requirement to several observations. The
binding distinguishes those checks without changing the requirement.
-/
@[rule "Every named check must have a unique combination of declaration and binding."]
def distinctBindings (checks : List (Lean.Name × Option Lean.Name)) (accepted : Bool) : Prop :=
  accepted = decide checks.Nodup

#guard (rules_for% [distinctBindings]).permits [(`ruleA, some `left), (`ruleA, some `right)] true
#guard (rules_for% [distinctBindings]).permits [(`ruleA, none), (`ruleA, none)] false

@[rule "For a generated case, the audit must link to the observed step in that run."]
def generatedLink (location : String × Nat) (target : String) : Prop :=
  target = s!"#{location.1}-{location.2}"

#guard (rules_for% [generatedLink]).permits ("test-L4", 4) "#test-L4-4"

/--
Two equal snapshots may share a record. If two different snapshots have
the same digest, keep their contents distinct.
-/
@[rule "Every snapshot reference must resolve to the original observation."]
def snapshot (input : List String × String) (index : Nat) : Prop := input.1[index]? = some input.2

#guard ! (rules_for% [snapshot]).permits (["before", "after"], "after") 0
#guard (rules_for% [snapshot]).permits (["before", "after"], "after") 1

/--
Removing private fields may make different responses look identical.
Keep the original comparison even when the publication omits the difference.
-/
@[rule "The audit must compare responses before withholding private fields."]
def responseMatch (responses : String × String) (matchesResponse : Bool) : Prop :=
  matchesResponse = (responses.1 == responses.2)

#guard ! (rules_for% [responseMatch]).permits ("private A", "private B") true

/--
Check the selected laws on the model as well as on the system under
test. Keep the two verdicts separate, even when both fail at the same step.
-/
@[rule "If the model violates a selected law, the audit must report a disagreement regardless of the driver result."]
def modelDisagreement (input : Bool × Nat) (status : Nat) : Prop :=
  status = if input.1 then 1 else input.2

#guard (rules_for% [modelDisagreement]).permits (true, 2) 1

/--
Finish one attempt before collecting the next. Keep counts and links for
the reading edition. The full observations and check results belong in the
saved evidence, including those omitted from the reading sample.
-/
@[rule "After saving an attempt, the audit must release its observations and check results."]
def retainedResults (attempts : List (List Finding) × List Finding) (resident : List Finding)
    : Prop :=
  resident = attempts.2

#guard (rules_for% [retainedResults]).permits ([[.kept], [.broken]], [.incomplete]) [.incomplete]
#guard ! (rules_for% [retainedResults]).permits ([[.broken]], []) [.broken]

@[rule "For each check, the exported results must include every evaluation in execution order."]
def exportedResults (attempts : List (List Finding)) (saved : List Finding) : Prop :=
  saved = attempts.flatten

#guard (rules_for% [exportedResults]).permits [[.kept], [], [.kept, .broken]]
  [.kept, .kept, .broken]
#guard ! (rules_for% [exportedResults]).permits [[.kept], [.broken]] [.broken, .kept]

end ReglurSpec.Evidence
