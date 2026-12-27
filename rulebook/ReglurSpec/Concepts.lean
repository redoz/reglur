import ReglurSpec.Execution
import ReglurSpec.Evidence

namespace ReglurSpec

/-- A lifecycle governs one field of an entity throughout its history. -/
@[entity name]
structure LifecycleDefinition where
  name : String
  entity : String
  field : String
  initial : String
  terminal : List String
  transitions : List (String × String)

@[relationship .manyToOne]
def governsField (life : LifecycleDefinition) (entity : EntityDefinition) : Prop :=
  life.entity = entity.name ∧ life.field ∈ entity.fields

namespace Publication
open Authoring

/-- An actor is an external role. Specialising a role carries its goals, not permissions. -/
@[entity name]
structure Actor where
  name : String
  generalRoles : List String

@[relationship (per actor := .any) (per general := .any)]
def specializes (actor general : Actor) : Prop := general.name ∈ actor.generalRoles

@[value]
structure Contract where
  intent : String := ""
  preconditions : List String := []
  success : List String := []
  guarantees : List String := []
  requirements : List String := []
deriving DecidableEq

def Contract.clauses (c : Contract) :=
  c.preconditions ++ c.success ++ c.guarantees ++ c.requirements

structure Examples where
  scenarios : List String := []
  actions : List String := []
  events : List String := []
deriving DecidableEq

@[value]
structure Goal where
  includes : List String := []
  points : List String := []
  contract : Contract := {}
  examples : Examples := {}
deriving DecidableEq

@[value]
structure Extension where
  base : String
  point : String
  condition : String

/--
A use case describes a goal. Several actors can share it. An included goal can have no direct actor.
-/
@[entity name]
structure UseCase where
  name : String
  actors : List String
  definition : Goal
  extensions : List Extension

/-- The declared roles pursue this goal directly. More specialised roles inherit it. -/
@[relationship (per actor := .any) (per goal := .any)]
def pursues (actor : Actor) (goal : UseCase) : Prop := actor.name ∈ goal.actors

@[relationship (per goal := .any) (per shared := .any)]
def includes (goal shared : UseCase) : Prop := shared.name ∈ goal.definition.includes

/-- The extension states when it contributes behaviour at a named point in the base. -/
@[relationship (per goal := .any) (per base := .any)]
def extendsAt (goal base : UseCase) : Prop :=
  ∃ link ∈ goal.extensions, link.base = base.name ∧ link.point ∈ base.definition.points

/--
An action is a request the system can accept or refuse. Its declaration identifies it across editions.
-/
@[entity name]
structure Action where
  name : String
  step : String
  requester : Option String
  rules : List String

@[relationship (per action := .exactly 1) (per step := .atMost 1)]
def declaredAs (action : Action) (step : StepDefinition) : Prop :=
  action.step = step.name ∧ step.purpose = .action

@[relationship (per actor := .any) (per action := .atMost 1)]
def requests (actor : Actor) (action : Action) : Prop := action.requester = some actor.name

@[relationship (per action := .any) (per rule := .any)]
def governedBy (action : Action) (rule : Requirement) : Prop :=
  rule.kind = .rule ∧ rule.name ∈ action.rules

/-- The scenarios illustrating this goal request the action. -/
@[relationship (per goal := .any) (per action := .any)]
def involves (goal : UseCase) (action : Action) : Prop :=
  action.name ∈ goal.definition.examples.actions

@[relationship (per goal := .any) (per requirement := .any)]
def specifies (goal : UseCase) (requirement : Requirement) : Prop :=
  requirement.name ∈ goal.definition.contract.clauses

@[relationship (per goal := .any) (per scenario := .any)]
def exemplifiedBy (goal : UseCase) (scenario : ScenarioDefinition) : Prop :=
  scenario.name ∈ goal.definition.examples.scenarios

@[domain]
structure Intent where
  actors : List Actor
  useCases : List UseCase
  actions : List Action

@[rule "The actions must correspond to the request steps in order. Each rule shown for an action must be a response rule in this book."]
def actionDeclarations (book : Rulebook) (intent : Intent) : Prop :=
  intent.actions.map (·.step) = (book.steps.filter (·.purpose == .action)).map (·.name)
    ∧ ∀ action ∈ intent.actions, ∀ name ∈ action.rules,
      name ∈ (book.requirements.filter (·.kind == .rule)).map (·.name)

@[invariant "Every actor, included goal and extended goal must resolve in the same edition. Each extension must name a point on its base."]
def knownParticipants (intent : Intent) : Prop :=
  let roles := intent.actors.map (·.name)
  (∀ actor ∈ intent.actors, ∀ role ∈ actor.generalRoles, role ∈ roles)
    ∧ (∀ action ∈ intent.actions, ∀ role ∈ action.requester.toList, role ∈ roles)
    ∧ ∀ goal ∈ intent.useCases,
      (∀ role ∈ goal.actors, role ∈ roles)
        ∧ (∀ id ∈ goal.definition.includes, id ∈ intent.useCases.map (·.name))
        ∧ ∀ link ∈ goal.extensions, ∃ base ∈ intent.useCases,
          base.name = link.base ∧ link.point ∈ base.definition.points

instance (intent : Intent) : Decidable (knownParticipants intent) := by
  unfold knownParticipants
  infer_instance

#guard Id.run do
  let base : UseCase := ⟨"pay", ["Buyer"], { points := ["receipt"], contract.intent := "Pay" }, []⟩
  let extra : UseCase :=
    ⟨"print", [], { contract.intent := "Print a receipt" }, [⟨"pay", "receipt", "requested"⟩]⟩
  let intent : Intent := ⟨[⟨"Buyer", []⟩], [extra, base], [⟨"charge", "charge", some "Buyer", []⟩]⟩
  return decide (knownParticipants intent)
    && ! decide (knownParticipants { intent with actors := [] })
    && ! decide (knownParticipants { intent with useCases := [extra] })
    && ! decide (knownParticipants {
      intent with
      useCases := [extra, { base with definition := { base.definition with points := [] } }]
    })

end Publication

namespace Execution

/-- An observer names a view of the system. Quick steps omit slow observers. -/
@[entity name]
structure Observer where
  name : String
  view : String
  slow : Bool

@[domain]
structure Vocabulary where
  steps : List Authoring.StepDefinition
  observers : List Observer

/-- The system under test supplies the actual responses, announcements and views. -/
@[entity name]
structure SystemUnderTest where
  name : String
  implementation : Evidence.Implementation

/-- A driver translates the vocabulary into operations on one system for these runs. -/
@[entity name]
structure Driver where
  name : String
  system : String
  runs : List Nat

@[relationship .manyToOne]
def exercises (driver : Driver) (system : SystemUnderTest) : Prop := driver.system = system.name

@[relationship .manyToOne]
def performedBy (run : Run) (driver : Driver) : Prop := run.number ∈ driver.runs

/-- A single step, even a simultaneous group, leaves one observation for all its checks. -/
@[entity position]
structure Observation where
  position : Nat × Nat
  report : Observations.Report

@[relationship .manyToOne]
def observedDuring (observation : Observation) (run : Run) : Prop :=
  observation.position.1 = run.number

@[relationship (per observation := .any) (per observer := .any)]
def consults (observation : Observation) (observer : Observer) : Prop :=
  ∃ view ∈ observation.report.observations, view.observer = observer.name

@[domain]
structure Session where
  systems : List SystemUnderTest
  drivers : List Driver
  runs : List Run
  observers : List Observer
  observations : List Observation

end Execution

namespace Evidence

/-- A check can yield a different result on each observation, even for the same script. -/
@[entity number]
structure Evaluation where
  number : Nat
  position : Nat × Nat
  check : String
  result : Finding

@[relationship .manyToOne]
def applies (evaluation : Evaluation) (check : Authoring.Check) : Prop :=
  evaluation.check = check.code

@[relationship .manyToOne]
def evaluates (evaluation : Evaluation) (observation : Execution.Observation) : Prop :=
  evaluation.position = observation.position

/-- An inspection counts examinations of generated output for one requirement in this audit. -/
@[entity requirement]
structure Inspection where
  requirement : String
  count : Nat

@[relationship (per inspection := .exactly 1) (per requirement := .atMost 1)]
def inspects (inspection : Inspection) (requirement : Authoring.Requirement) : Prop :=
  inspection.requirement = requirement.name

@[domain]
structure Audit where
  checks : List Authoring.Check
  observations : List Execution.Observation
  evaluations : List Evaluation
  inspections : List Inspection

@[invariant "Every driver evaluation must identify one check and one observation in this audit. An inspection must count at least one examination of output."]
def attributable (audit : Audit) : Prop :=
  domain_valid% audit [applies, evaluates] ∧ ∀ inspection ∈ audit.inspections, inspection.count > 0

instance (audit : Audit) : Decidable (attributable audit) := by
  unfold attributable
  infer_instance

#guard Id.run do
  let audit : Audit :=
    ⟨[⟨"C01", none⟩], [⟨(1, 2), ⟨["ok"], some [], []⟩⟩], [⟨1, (1, 2), "C01", .kept⟩], []⟩
  return decide (attributable audit) && ! decide (attributable { audit with checks := [] })
    && ! decide
      (attributable { audit with observations := audit.observations ++ audit.observations })
    && ! decide (attributable { audit with inspections := [⟨"rule", 0⟩] })

end Evidence
end ReglurSpec
