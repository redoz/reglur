import ReglurSpec.Chapters

namespace ReglurSpec

namespace Authoring
chapter "Writing a rulebook" where
  description := "A rulebook describes a domain and the behaviour expected of a system. Authors name the actions people can take, the rules that govern them and the laws that must hold. Scenarios show what those promises mean in particular circumstances.\n\nThis book specifies Reglur itself. Use the checked Lean statements to settle the conditions they express. The accompanying instructions give the syntax, formats and conventions needed to apply them. Examples illustrate particular cases. A proof establishes its conclusion under its assumptions; a driver run supplies evidence for the scripts it ran.\n\nTo implement Reglur, start with A complete example. A compatible implementation accepts the same author input and produces the specified observable behaviour. It may use different internal representations. Where a rule permits several outcomes, any permitted outcome is valid."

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

@[invariant "Each example names only requirements in its own rulebook"]
def knownRequirements (book : Rulebook) : Prop :=
  ∀ scenario ∈ book.scenarios, ∀ name ∈ scenario.illustrates,
    name ∈ book.requirements.map (·.name)

@[invariant "A requirement belongs to a chapter in the book or directly to the book"]
def knownChapters (book : Rulebook) : Prop :=
  ∀ requirement ∈ book.requirements, ∀ name ∈ requirement.owner.toList,
    name ∈ book.chapters.map (·.name)

/-- Use the field names of the request or the parameter names after the model. A trailing question mark changes Lean's JSON encoding. Reject it when assembling the vocabulary, including on an action or fixture input. -/
@[invariant "Each input of a step has a distinct, nonempty name without a trailing question mark"]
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
  description := "The author writes a scenario. Reglur runs it against a fresh model. The scenario can use responses, announcements and observations to decide what to do next. The resulting script tells the driver exactly what to replay."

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

/-- A declaration's qualified name identifies the scenario in the catalog. The title appears in list and start. If two declarations have the same title, record and number both. Never combine scripts by title. -/
@[rule "Give each recorded script its scenario title in declaration order, keeping repeated titles"]
def scriptTitles (scenarios : List ScenarioDefinition) (titles : List String) : Prop :=
  titles = scenarios.map (·.title)

/-- Recording a written scenario gives one script, even when the actions in a step can happen in several orders. -/
@[relationship (per script := .exactly 1) (per scenario := .exactly 1)]
def records (script : Script) (scenario : ScenarioDefinition) : Prop :=
  script.scenario = scenario.name

instance (script : Script) (scenario : ScenarioDefinition) : Decidable (records script scenario) :=
  inferInstanceAs (Decidable (script.scenario = scenario.name))

@[domain]
structure Edition where
  scenarios : List ScenarioDefinition
  scripts : List Script

@[invariant "Every written scenario in a finished book has exactly one script, and every such script has a scenario"]
def correspondence (edition : Edition) : Prop :=
  domain_valid% edition [records]

instance (edition : Edition) : Decidable (correspondence edition) := by
  unfold correspondence; infer_instance

@[rule "Every request names a declared step and supplies its named inputs"]
def completeRequests (book : Rulebook) (script : Script) : Prop :=
  ∀ step ∈ script.steps, ∀ request ∈ step.requests,
    ∃ declaration ∈ book.steps, declaration.name = request.step ∧
      (request.arguments.map Prod.fst).mergeSort = declaration.inputs.mergeSort

/-- A fixture establishes circumstances. It is not evidence that a business action works. -/
@[rule "Run setup on its own. Only actions can be taken together."]
def separateSetup (book : Rulebook) (script : Script) : Prop :=
  ∀ step ∈ script.steps, step.requests ≠ [] ∧
    (step.requests.length > 1 → ∀ request ∈ step.requests,
      ∃ declaration ∈ book.steps, declaration.name = request.step ∧ declaration.purpose = .action)

def scriptRules := rules_for% [completeRequests, separateSetup]

structure Path where
  steps : List Step
  expectationsHold : Bool
deriving DecidableEq

@[rule "Every expectation must hold in every possible order of concurrent actions"]
def expectations (paths : List Path) (_script : Script) : Prop :=
  ∀ path ∈ paths, path.expectationsHold = true

/-- The system under test cannot choose which step the scenario asks for next. -/
@[rule "Every possible path must give the same requests in the same steps"]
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
  description := "Readers need to know what they can ask the system to do. The driver also needs to know how to establish the circumstances in each example. Both descriptions come from the same declarations."

structure Edition where
  actions : List StepDefinition
  vocabulary : List StepDefinition
  examples : List String

@[rule "List actions as capabilities. Keep fixtures out of that list."]
def capabilities (book : Rulebook) (edition : Edition) : Prop :=
  edition.actions = book.steps.filter (·.purpose == .action)

@[rule "Give the driver every action and fixture with the same input names and purpose"]
def vocabulary (book : Rulebook) (edition : Edition) : Prop :=
  edition.vocabulary = book.steps

@[rule "Publish the written examples under their own titles, in order, without adding generated runs"]
def examples (book : Rulebook) (edition : Edition) : Prop :=
  edition.examples = book.scenarios.map (·.title)

def rules := rules_for% [capabilities, vocabulary, examples]

structure Reading where
  requirements : List Requirement
  selected : Option Lean.Name

def Reading.includes (reading : Reading) (requirement : Requirement) : Bool :=
  match reading.selected with
  | none => true
  | some selected => requirement.owner.any (selected.isPrefixOf ·)

@[rule "Read the whole book or one chapter with its children. Keep each requirement under its original owner."]
def scope (reading : Reading) (visible : List Requirement) : Prop :=
  visible = reading.requirements.filter reading.includes

@[evidence "Returning to the whole book restores every requirement"]
theorem whole (requirements : List Requirement) :
    scope ⟨requirements, none⟩ requirements := by
  change requirements = requirements.filter (fun _ => true)
  induction requirements with
  | nil => rfl
  | cons _ rest ih => simp only [List.filter_cons, ↓reduceIte, ← ih]

end Publication
end ReglurSpec
