import ReglurSpec.Chapters

namespace ReglurSpec

namespace Authoring
chapter "Writing a rulebook" where
  description := "A rulebook describes a domain and the expected behaviour of the system under test. Authors name the actions people can take, the rules that govern them and the laws that must hold. Scenarios show how these requirements apply in specific circumstances.\n\nThis book specifies Reglur itself. The chapter “A complete example” follows two requests from the written scenario to the driver’s responses.\n\nThe checked Lean statements give the exact requirements. A proof establishes its conclusion under its assumptions. A driver run supplies evidence for the scripts it executes."

inductive Purpose where
  | action | fixture
deriving DecidableEq, Lean.ToExpr

@[entity name]
structure StepDefinition where
  name : String
  inputs : List String
  purpose : Purpose
deriving DecidableEq, Lean.ToExpr

inductive Kind where
  | rule | invariant | transition
deriving DecidableEq, Lean.ToExpr

@[entity name]
structure Requirement where
  name : String
  title : String
  kind : Kind
  owner : Option Lean.Name
deriving DecidableEq

@[entity name]
structure ScenarioDefinition where
  name : String
  title : String
  illustrates : List String
deriving DecidableEq

/-- A requirement outside a chapter belongs directly to the rulebook. Its owner does not restrict where it applies. -/
@[relationship (per requirement := .atMost 1) (per sectionOwner := .any)]
def belongsTo (requirement : Requirement) (sectionOwner : Composition.ChapterDefinition) : Prop :=
  requirement.owner = some sectionOwner.name

/-- One scenario can illustrate several requirements, even across chapters. A requirement can have several examples. -/
@[relationship (per scenario := .any) (per requirement := .any)]
def illustrates (scenario : ScenarioDefinition) (requirement : Requirement) : Prop :=
  requirement.name ∈ scenario.illustrates

@[domain]
structure Rulebook where
  chapters : List Composition.ChapterDefinition
  steps : List StepDefinition
  requirements : List Requirement
  scenarios : List ScenarioDefinition

@[invariant "Each example must name only requirements in its own rulebook."]
def knownRequirements (book : Rulebook) : Prop :=
  ∀ scenario ∈ book.scenarios, ∀ name ∈ scenario.illustrates,
    name ∈ book.requirements.map (·.name)

@[invariant "Each requirement must belong to a chapter in the book or directly to the book."]
def knownChapters (book : Rulebook) : Prop :=
  ∀ requirement ∈ book.requirements, ∀ name ∈ requirement.owner.toList,
    name ∈ book.chapters.map (·.name)

/-- Use the request field names or the names of the parameters that follow the model. A trailing question mark changes Lean's JSON encoding. When assembling the vocabulary, reject action or fixture input names that end in a question mark. -/
@[invariant "Within a step, each input must have a distinct, nonempty name without a trailing question mark."]
def namedInputs (book : Rulebook) : Prop :=
  ∀ step ∈ book.steps, step.inputs.Nodup ∧ ∀ name ∈ step.inputs, name ≠ "" ∧ name.endsWith "?" = false

instance (book : Rulebook) : Decidable (namedInputs book) := by
  unfold namedInputs; infer_instance
instance (book : Rulebook) : Decidable (knownRequirements book) := by
  unfold knownRequirements; infer_instance
instance (book : Rulebook) : Decidable (knownChapters book) := by
  unfold knownChapters; infer_instance

end Authoring

namespace Recording
open Authoring

chapter "From scenario to script" where
  description := "The author writes a scenario. Reglur runs it against a fresh model. The scenario can use expected responses, announcements and observations to decide what to do next. The resulting script tells the driver exactly what to replay."

structure Request where
  step : String
  arguments : List (String × String)
deriving DecidableEq

structure Step where
  requests : List Request
  thorough : Bool
deriving DecidableEq

@[entity scenario]
structure Script where
  scenario : String
  steps : List Step
deriving DecidableEq

/-- The declaration's qualified name identifies the scenario in the catalog. The title appears in list and start. If two declarations have the same title, record both. Give each script its own number. Never combine scripts by title. -/
@[rule "Reglur must list script titles in scenario declaration order, preserving repeated scenario titles."]
def scriptTitles (scenarios : List ScenarioDefinition) (titles : List String) : Prop :=
  titles = scenarios.map (·.title)

/-- Even if the actions in a step can occur in several orders, Reglur records one script per written scenario. -/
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
def correspondence (edition : Edition) : Prop :=
  domain_valid% edition [records]

instance (edition : Edition) : Decidable (correspondence edition) := by
  unfold correspondence; infer_instance

@[rule "Each request must name a declared step. It must supply exactly the named inputs for that step."]
def completeRequests (book : Rulebook) (script : Script) : Prop :=
  ∀ step ∈ script.steps, ∀ request ∈ step.requests,
    ∃ declaration ∈ book.steps, declaration.name = request.step ∧
      (request.arguments.map Prod.fst).mergeSort = declaration.inputs.mergeSort

/-- A fixture establishes circumstances. It is not evidence that a business action works. -/
@[rule "Each step must contain at least one request. If a step contains several requests, each must be an action."]
def separateSetup (book : Rulebook) (script : Script) : Prop :=
  ∀ step ∈ script.steps, step.requests ≠ [] ∧
    (step.requests.length > 1 → ∀ request ∈ step.requests,
      ∃ declaration ∈ book.steps, declaration.name = request.step ∧ declaration.purpose = .action)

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

theorem determined (paths : List Path) (path : Path) (possible : path ∈ paths)
    (first second : Script) (a : oneScript paths first) (b : oneScript paths second) :
    first.steps = second.steps :=
  (a path possible).symm.trans (b path possible)

end Recording

namespace Publication
open Authoring

chapter "The reading edition and the driver" where
  description := "Readers need to know which actions they can request from the system under test. The driver also needs to know how to set up each example. Both descriptions come from the same declarations."

structure Edition where
  actions : List StepDefinition
  vocabulary : List StepDefinition
  examples : List String

@[rule "The reading edition must list all actions and no fixtures as capabilities."]
def capabilities (book : Rulebook) (edition : Edition) : Prop :=
  edition.actions = book.steps.filter (·.purpose == .action)

@[rule "The driver vocabulary must list every action and fixture in declaration order with its declared input names and purpose."]
def vocabulary (book : Rulebook) (edition : Edition) : Prop :=
  edition.vocabulary = book.steps

@[rule "The reading edition must list only the written examples under their own titles in declaration order."]
def examples (book : Rulebook) (edition : Edition) : Prop :=
  edition.examples = book.scenarios.map (·.title)

def rules := rules_for% [capabilities, vocabulary, examples]

/-- In print, place checked statements, theorem types, definitions and fenced Lean samples in the Lean reference appendix.
Keep each requirement, its explanation, its decision tables and its evidence links together in the main text.
Link each statement and Lean sample to its source in both directions. Include page numbers for readers of paper copies.
Lean statements, definitions, proofs and examples must retain their indentation and use syntax highlighting.
Within prose, the print edition must distinguish backtick-delimited Lean expressions from the surrounding text.
In prose and tables, monospace text must have a light background that follows the text across line breaks.
Use monospace for literal values in generated readings, decision tables and example responses. Keep double quotes around strings. Omit the quotation marks around enumeration labels.
For JSON examples, inputs and expected responses, the edition must indent nested values and distinguish keys from literals.
When a line exceeds the available width, it must wrap without clipping or changing any literal.
For both languages, the edition must distinguish syntax with contrasting colours and work offline. -/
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
theorem whole (requirements : List Requirement) :
    scope ⟨requirements, none⟩ requirements := by
  change requirements = requirements.filter (fun _ => true)
  induction requirements with
  | nil => rfl
  | cons _ rest ih => simp only [List.filter_cons, ↓reduceIte, ← ih]

end Publication
end ReglurSpec
