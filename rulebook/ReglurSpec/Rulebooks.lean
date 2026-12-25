import ReglurSpec.Chapters

namespace ReglurSpec

namespace Authoring
chapter "Writing a rulebook" where
  description := "A rulebook describes a domain and the expected behaviour of the system under test. Authors name the actions people can take, the rules that govern them and the laws that must hold. Scenarios show how these requirements apply in specific circumstances.\n\nThis book specifies Reglur itself. The chapter “A complete example” follows two requests from the written scenario to the driver’s responses.\n\nThe checked Lean statements give the exact requirements. A proof establishes its conclusion under its assumptions. A driver run supplies evidence for the scripts it executes."

@[value]
inductive Purpose where
  | action
  | event
  | fixture
deriving DecidableEq, Lean.ToExpr

/--
Choose the purpose by meaning. A fixture establishes circumstances. An action is a request.
An event occurs without a requester. The passage of time can trigger reminders, for example.
Use `@[fixture]`, `@[action]` or `@[event]` exactly once per step declaration.
An expectation checks a result. It does not introduce another step.
-/
@[rule "Each step declaration must have one purpose. A missing requester must not turn an action into an event."]
def stepPurpose (tags : List Purpose) (purpose : Purpose) : Prop := tags = [purpose]

#guard (rules_for% [stepPurpose]).permits [.event] .event
#guard ! (rules_for% [stepPurpose]).permits [.action, .event] .event
#guard ! (rules_for% [stepPurpose]).permits [.fixture, .event] .fixture

/--
A step tells a scenario what it can do. A fixture sets up the starting conditions,
an action makes a request and an event records an occurrence without a requester.
-/
@[entity name]
structure StepDefinition where
  name : String
  inputs : List String
  purpose : Purpose
deriving DecidableEq, Lean.ToExpr

@[value]
inductive Kind where
  | rule
  | invariant
  | transition
deriving DecidableEq, Lean.ToExpr

/--
A requirement states what the system must do. A rule relates an input to an answer.
An invariant constrains each observation. A transition law compares two successive observations.
Scenarios illustrate requirements; proofs establish them under stated assumptions.
-/
@[entity name]
structure Requirement where
  name : String
  title : String
  kind : Kind
  owner : Option Lean.Name
deriving DecidableEq

/--
A scenario describes one example, starting from a fresh model. The author can name
the requirements it illustrates. Other requirements can still apply to its steps.
-/
@[entity name]
structure ScenarioDefinition where
  name : String
  title : String
  illustrates : List String
deriving DecidableEq

/--
A requirement outside a chapter belongs directly to the rulebook. Its owner does not restrict where it applies.
-/
@[relationship (per requirement := .atMost 1) (per sectionOwner := .any)]
def belongsTo (requirement : Requirement) (sectionOwner : Composition.ChapterDefinition) : Prop :=
  requirement.owner = some sectionOwner.name

/--
One scenario can illustrate several requirements, even across chapters. A requirement can have several examples.
-/
@[relationship (per scenario := .any) (per requirement := .any)]
def illustrates (scenario : ScenarioDefinition) (requirement : Requirement) : Prop :=
  requirement.name ∈ scenario.illustrates

/-- A family supplies a separate example for each combination of public parameter values. -/
@[entity name]
structure ScenarioFamily where
  name : String
  rows : List (List (String × String))
  tags : List String

/-- A proof establishes its conclusions under its assumptions. Only conclusions supply links. -/
@[entity name]
structure Proof where
  name : String
  conclusions : List String

@[relationship (per proof := .atLeast 1) (per requirement := .any)]
def establishes (proof : Proof) (requirement : Requirement) : Prop :=
  requirement.name ∈ proof.conclusions

/-- A check selects a law to run. Two selections can apply the same requirement differently. -/
@[entity code]
structure Check where
  code : String
  requirement : Option String

@[relationship (per check := .atMost 1) (per requirement := .any)]
def tests (check : Check) (requirement : Requirement) : Prop :=
  check.requirement = some requirement.name

instance (s : ScenarioDefinition) (r : Requirement) : Decidable (illustrates s r) := by
  unfold illustrates
  infer_instance

instance (p : Proof) (r : Requirement) : Decidable (establishes p r) := by
  unfold establishes
  infer_instance

instance (c : Check) (r : Requirement) : Decidable (tests c r) := by
  unfold tests
  infer_instance

@[domain]
structure Rulebook where
  chapters : List Composition.ChapterDefinition
  steps : List StepDefinition
  requirements : List Requirement
  scenarios : List ScenarioDefinition
  families : List ScenarioFamily := []
  proofs : List Proof := []
  checks : List Check := []

@[rule "Each requirement must link to every related scenario, check and proof once, in declaration order within each group."]
def evidenceLinks (input : Rulebook × Requirement) (links : List String) : Prop :=
  let (book, requirement) := input
  links
    = (book.scenarios.filter (fun s => decide (illustrates s requirement))).map (·.name)
      ++ (book.checks.filter (fun c => decide (tests c requirement))).map (·.code)
      ++ (book.proofs.filter (fun p => decide (establishes p requirement))).map (·.name)

@[invariant "Each published proof must conclude at least one requirement. Proofs and checks may cite only requirements in this book."]
def evidenceTargets (book : Rulebook) : Prop :=
  let names := book.requirements.map (·.name)
  (∀ proof ∈ book.proofs, proof.conclusions ≠ [] ∧ ∀ name ∈ proof.conclusions, name ∈ names)
    ∧ ∀ check ∈ book.checks, ∀ name ∈ check.requirement.toList, name ∈ names

instance (book : Rulebook) : Decidable (evidenceTargets book) := by
  unfold evidenceTargets
  infer_instance

#guard Id.run do
  let book : Rulebook := {
    chapters := []
    steps := []
    requirements := [⟨"Order.total", "Total", .rule, none⟩]
    scenarios := []
    proofs := [⟨"Order.exact", ["Order.total", "Order.total"]⟩]
    checks := [⟨"C01", some "Order.total"⟩]
  }
  let links := (rules_for% [evidenceLinks]).permits (book, ⟨"Order.total", "Total", .rule, none⟩)
  return links ["C01", "Order.exact"] && ! links ["Order.exact", "C01"]
    && ! links ["C01", "Order.exact", "Order.exact"] && decide (evidenceTargets book)
    && ! decide (evidenceTargets { book with proofs := [⟨"Order.exact", []⟩] })
    && ! decide (evidenceTargets { book with checks := [⟨"C01", some "Other.total"⟩] })

@[invariant "Each scenario must name only requirements in its own rulebook."]
def knownRequirements (book : Rulebook) : Prop :=
  ∀ scenario ∈ book.scenarios, ∀ name ∈ scenario.illustrates, name ∈ book.requirements.map (·.name)

@[invariant "Each requirement must belong to a chapter in the book or directly to the book."]
def knownChapters (book : Rulebook) : Prop :=
  ∀ requirement ∈ book.requirements, ∀ name ∈ requirement.owner.toList,
    name ∈ book.chapters.map (·.name)

/--
Use the request field names or the names of the parameters that follow the model. A trailing question mark changes Lean's JSON encoding. When assembling the vocabulary, reject step input names that end in a question mark.
-/
@[invariant "Within a step, each input must have a distinct, nonempty name without a trailing question mark."]
def namedInputs (book : Rulebook) : Prop :=
  ∀ step ∈ book.steps,
    step.inputs.Nodup ∧ ∀ name ∈ step.inputs, name ≠ "" ∧ name.endsWith "?" = false

instance (book : Rulebook) : Decidable (namedInputs book) := by unfold namedInputs; infer_instance
instance (book : Rulebook) : Decidable (knownRequirements book) := by
  unfold knownRequirements; infer_instance
instance (book : Rulebook) : Decidable (knownChapters book) := by
  unfold knownChapters; infer_instance

end Authoring

namespace Recording
open Authoring

chapter "From scenario to script" where
  description := "The author writes a scenario. Reglur runs it against a fresh model. The scenario can use expected responses, announcements and observations to decide what to do next. The resulting script tells the driver exactly what to replay."

@[value]
structure Request where
  step : String
  arguments : List (String × String)
deriving DecidableEq

@[value]
structure Step where
  requests : List Request
  thorough : Bool
deriving DecidableEq

/--
A script fixes the requests and their order after the model has run a scenario.
The driver replays those requests even if the system under test gives a different answer.
-/
@[entity scenario]
structure Script where
  scenario : String
  steps : List Step
deriving DecidableEq

/--
The declaration's qualified name identifies the scenario in the catalog. The title appears in list and start. If two declarations have the same title, record both. Give each script its own number. Never combine scripts by title.
-/
@[rule "Reglur must list script titles in scenario declaration order, preserving repeated scenario titles."]
def scriptTitles (scenarios : List ScenarioDefinition) (titles : List String) : Prop :=
  titles = scenarios.map (·.title)

/--
Even if the actions in a step can occur in several orders, Reglur records one script per written scenario.
-/
@[relationship (per script := .exactly 1) (per scenario := .exactly 1)]
def records (script : Script) (scenario : ScenarioDefinition) : Prop :=
  script.scenario = scenario.name

instance (script : Script) (scenario : ScenarioDefinition) : Decidable (records script scenario) :=
  inferInstanceAs (Decidable (script.scenario = scenario.name))

@[domain]
structure Edition where
  scenarios : List ScenarioDefinition
  scripts : List Script

@[invariant "In a finished book, each written scenario must have exactly one script. Each such script must correspond to exactly one scenario."]
def correspondence (edition : Edition) : Prop := domain_valid% edition [records]

instance (edition : Edition) : Decidable (correspondence edition) := by
  unfold correspondence; infer_instance

/-- A script uses a step declaration when at least one request names that step. -/
@[relationship (per script := .any) (per declaration := .any)]
def uses (script : Script) (declaration : StepDefinition) : Prop :=
  ∃ step ∈ script.steps, ∃ request ∈ step.requests, request.step = declaration.name

@[rule "Each request must name a declared step. It must supply exactly the named inputs for that step."]
def completeRequests (book : Rulebook) (script : Script) : Prop :=
  ∀ step ∈ script.steps, ∀ request ∈ step.requests, ∃ declaration ∈ book.steps,
    declaration.name = request.step
      ∧ (request.arguments.map Prod.fst).mergeSort = declaration.inputs.mergeSort

/-- A fixture establishes circumstances. It is not evidence that a business action works. -/
@[rule "Each step must contain at least one request. Only actions and events may occur together."]
def separateSetup (book : Rulebook) (script : Script) : Prop :=
  ∀ step ∈ script.steps,
    step.requests ≠ []
      ∧ (step.requests.length > 1
        → ∀ request ∈ step.requests, ∃ declaration ∈ book.steps,
          declaration.name = request.step ∧ declaration.purpose ≠ .fixture)

def scriptRules := rules_for% [completeRequests, separateSetup]

structure Path where
  steps : List Step
  expectationsHold : Bool
deriving DecidableEq

@[rule "Every expectation must hold in every possible order of concurrent actions."]
def expectations (paths : List Path) (_script : Script) : Prop :=
  ∀ path ∈ paths, path.expectationsHold = true

/-- The system under test cannot choose which step the scenario asks for next. -/
@[rule "Every possible path must produce the same steps with the same requests."]
def oneScript (paths : List Path) (script : Script) : Prop :=
  ∀ path ∈ paths, path.steps = script.steps

def recordingRules := rules_for% [expectations, oneScript]

theorem determined
    (paths : List Path) (path : Path) (possible : path ∈ paths)
    (first second : Script) (a : oneScript paths first) (b : oneScript paths second)
    : first.steps = second.steps :=
  (a path possible).symm.trans (b path possible)

end Recording

namespace Publication
open Authoring

chapter "The reading edition and the driver" where
  description := "Readers need to know which actions they can request from the system under test. The driver also needs to know how to set up each example. Both descriptions come from the same declarations."

structure Edition where
  actions : List StepDefinition
  events : List StepDefinition
  vocabulary : List StepDefinition
  examples : List String

/--
In both editions, number actions (A), events (E) and written scenarios (S) separately.
Show fixtures as setup. Identify events even when the book does not name any participants.
-/
@[rule "The reading edition must list actions as capabilities and events separately. It must exclude fixtures from both lists."]
def capabilities (book : Rulebook) (edition : Edition) : Prop :=
  edition.actions = book.steps.filter (·.purpose == .action)
    ∧ edition.events = book.steps.filter (·.purpose == .event)

/--
Events use the same action cases, inputs and responses as requests. Changing an action into an event
does not change the driver contract or fingerprint. Only a fixture carries the setup flag.
-/
@[rule "The driver vocabulary must list each step in declaration order. It must encode events as ordinary actions."]
def vocabulary (book : Rulebook) (edition : Edition) : Prop :=
  edition.vocabulary
    = book.steps.map fun step =>
      if step.purpose == .event then { step with purpose := .action } else step

@[rule "The reading edition must number the written scenarios in declaration order and retain their titles."]
def examples (book : Rulebook) (edition : Edition) : Prop :=
  edition.examples = book.scenarios.map (·.title)

def rules := rules_for% [capabilities, vocabulary, examples]

/--
In print, place checked statements, theorem types, definitions and fenced Lean samples in the Lean reference appendix.
Keep each requirement, its explanation, its decision tables and its evidence links together in the main text.
Link each statement and Lean sample to its source in both directions. Include page numbers for readers of paper copies.
Lean statements, definitions, proofs and examples must retain their indentation and use syntax highlighting.
Within prose, the print edition must distinguish backtick-delimited Lean expressions from the surrounding text.
In prose and tables, monospace text must have a light background that follows the text across line breaks.
Use monospace for literal values in generated readings, decision tables and example responses. Keep double quotes around strings. Omit the quotation marks around enumeration labels.
For JSON examples, inputs and expected responses, the edition must indent nested values and distinguish keys from literals.
When a line exceeds the available width, it must wrap without clipping or changing any literal.
For both languages, the edition must distinguish syntax with contrasting colours and work offline.
-/
@[rule "For offline printing, the Typst source must contain the same publication data as the HTML edition in one file."]
def printEdition (publication : String) (files : List String) : Prop :=
  files.length = 1 ∧ files.any (·.contains publication) = true

structure Reading where
  requirements : List Requirement
  selected : Option Lean.Name

def Reading.includes (reading : Reading) (requirement : Requirement) : Bool :=
  match reading.selected with
  | none => true
  | some selected => requirement.owner.any (selected.isPrefixOf ·)

@[rule "The reading edition must show the whole book or one chapter with its descendants. Each requirement must retain its original owner."]
def scope (reading : Reading) (visible : List Requirement) : Prop :=
  visible = reading.requirements.filter reading.includes

@[evidence "Returning to the whole book restores every requirement."]
theorem whole (requirements : List Requirement) : scope ⟨requirements, none⟩ requirements := by
  change requirements = requirements.filter (fun _ => true)
  induction requirements with
  | nil => rfl
  | cons _ rest ih => simp only [List.filter_cons, ↓ reduceIte, ← ih]

end Publication
end ReglurSpec
