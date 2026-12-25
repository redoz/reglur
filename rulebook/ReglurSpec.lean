import ReglurSpec.Validation
import ReglurSpec.Decisions
import ReglurSpec.Laws
import ReglurSpec.Evidence
import ReglurSpec.Edition
import ReglurSpec.Behaviour
import ReglurSpec.Vocabulary
import ReglurSpec.Snapshots
import ReglurSpec.Commands
import ReglurSpec.Families
import ReglurSpec.Attachments
import ReglurSpec.Search
import ReglurSpec.Language
import ReglurSpec.Concurrency
import ReglurSpec.Identity
import ReglurSpec.Worked
import ReglurSpec.Processes

namespace ReglurSpec

open Lean

deriving instance Lean.FromJson for Action

private def responseChecks (rules : Reglur.Rules Input Response) (select : Action → Option Input) :=
  rules.requirements.flatMap fun rule =>
    ((Reglur.Rules.mk [rule]).laws fun seen => do
      let some json := seen.action
        | return none
      let some input := select (← fromJson? json)
        | return none
      unless Evidence.constrainsResponse (rule.permits input) do
        return none
      return some (input, ← fromJson? seen.returned)).map Reglur.Law.forAction

def validationChecks :=
  responseChecks Validation.rules fun action => (Action.input.validate action).map (·.book)

def decisionChecks := responseChecks Decisions.rules Action.input.resolve

def publicationChecks := responseChecks Commands.publicationRules Action.input.publish

def scenarioChecks := responseChecks Commands.scenarioRules Action.input.runScenario

def lawChecks := responseChecks Commands.lawRules Action.input.checkLaw

namespace Validation.Relationships.Endpoints

open Reglur.Scenario

@[scenario "Reglur rejects an optional relationship with an unknown source.",
  illustrates [endpoints]]
def missingSource : Scenario Unit := do
  let broken :=
    ourDomain.relationships.map fun r => { r with source := "Unknown", perSource := ⟨0, none⟩ }
  let response ← validate { ourDomain with relationships := broken }
  expect response = .rejected

end Validation.Relationships.Endpoints

def assembly : Composition.Assembly := ⟨`ReglurSpec, Composition.describe declared_chapters%⟩

namespace Goals

def assemble : Reglur.UseCase where
  title := "Assemble a rulebook"
  behaviour := [``Authoring.assemblyProblem, ``Authoring.gather, ``Composition.placeChapters]

def create : Reglur.UseCase where
  title := "Create a rulebook"
  actors := [rulebookAuthor]
  includes := [assemble]
  behaviour := [``Authoring.actionCases, ``Authoring.stepName, ``Behaviour.projectedInput]

def edit : Reglur.UseCase where
  title := "Edit a rulebook"
  actors := [rulebookAuthor]
  includes := [assemble]
  behaviour := [``Publication.English.previewRows, ``Commands.vocabularyStatus]

def validate : Reglur.UseCase where
  title := "Validate a rulebook"
  actors := [rulebookAuthor]
  behaviour := [
    ``Validation.Validate, ``Validation.selfValidation, ``Decisions.Resolve,
    ``Decisions.disagreement
  ]

def explore : Reglur.UseCase where
  title := "Explore behaviour"
  actors := [rulebookReader]
  behaviour := [
    ``Processes.fromState, ``Processes.selection, ``Publication.interaction,
    ``Exploration.reachedGoals
  ]

def verify : Reglur.UseCase where
  title := "Verify a system"
  actors := [rulebookAuthor]
  behaviour := [
    ``Commands.RunScenario, ``Commands.CheckLaw, ``Commands.auditPasses,
    ``Commands.casePositions, ``Evidence.implementationIdentity, ``Execution.Observations.responses,
    ``Behaviour.groupAnswer, ``Evidence.groupCoverage, ``Commands.familyRows,
    ``Evidence.obligation, ``Evidence.outsideGroups
  ]
  extensionPoints := ["the comparison result"]

def investigate : Reglur.UseCase where
  title := "Investigate a disagreement"
  actors := [rulebookAuthor]
  behaviour := [
    ``Evidence.auditLinks, ``Evidence.replay, ``Evidence.compatibleEdition, ``Evidence.repeated,
    ``Evidence.reduction
  ]
  extendsAt :=
    [⟨verify, "the comparison result", "the actual response differs from the prediction"⟩]

def publish : Reglur.UseCase where
  title := "Publish a rulebook"
  actors := [rulebookAuthor]
  behaviour := [``Commands.Publish, ``Commands.editions, ``Publication.printEdition]

end Goals

declare_rulebook "Reglur" where
  participants := participants
  useCases := [Goals.create, Goals.edit, Goals.validate, Goals.explore, Goals.verify,
    Goals.investigate, Goals.publish]
  diagramNotes := [``Recording.records, ``Authoring.belongsTo]
  sourceLink := fun s => Reglur.generatorRevision.map fun rev => s.github "redoz/reglur" rev "rulebook"
  laws := validationChecks ++ decisionChecks ++ publicationChecks ++ scenarioChecks ++ lawChecks

private def totalChecks (total : Nat) (response : Response) :=
  scenarioChecks.mapM fun law =>
    law.check {
      action := some (toJson (Action.runScenario total))
      returned := toJson response
      before := []
      after := []
      announced := .arr #[]
    }

#guard (totalChecks 5 .scenarioPassed).toOption == some [some true, none]
#guard (totalChecks 2 .scenarioFailed).toOption == some [none, some true]
#guard (totalChecks 2 .scenarioPassed).toOption == some [none, some false]

#eval rulebook.check
run_meta Publication.English.checkPreview rulebook.catalog
#guard rulebook.rulesBreakLaws.isEmpty
#eval show IO Unit from do
  if let .error reason := inspectEdition rulebook then throw (IO.userError reason)
  let missingSteps := { rulebook with vocabulary := some "{\"actions\":[]}" }
  let .error "publication disagrees with declarations" := inspectEdition missingSteps
    | throw (IO.userError
        "the driver vocabulary lost its actions without breaking the publication rules")

-- A driver check must have a readable counterpart in our own published book.
-- Match by declaration, so reusing a title cannot hide a missing rule.
private def hasReading (catalog : Array Json) (name : Name) : Bool :=
  catalog.any fun entry =>
    entry.getObjValD "id" == .str name.toString && entry.getObjValD "kind" == .str "rule"
      && (entry.getObjValD "reading").getArr?.toOption.any (!·.isEmpty)

private def checkedRules := rulebook.laws.filterMap (·.source)

#guard ((Json.parse rulebook.catalog).bind Json.getArr?).toOption.any fun catalog =>
  checkedRules.all (hasReading catalog)

-- Check the published links themselves. Placement is an assumption of the
-- uniqueness proof; neither it nor the build-only law is a driver check.
private def published (catalog : Array Json) (name : Name) : Evidence.Links :=
  let linked := fun kind =>
    catalog.any fun entry =>
      entry.getObjValD "kind" == .str kind
        && (entry.getObjValD "targets").getArr?.toOption.any (·.contains (.str name.toString))
  ⟨linked "scenario", rulebook.laws.any (·.source == some name), linked "proof"⟩

#guard ((Json.parse rulebook.catalog).bind Json.getArr?).toOption.any fun catalog =>
  let sources := fun name =>
    Evidence.Sources.mk name [``Decisions.conflict] [``Decisions.conflict]
      [``Decisions.conflict, ``Composition.uniqueNames]
  [``Decisions.conflict, ``Composition.uniqueNames, ``Composition.placeChapters].all fun name =>
    Evidence.rules.permits (sources name) (published catalog name)

-- A chapter is a place to find a requirement, not a filter on its behaviour.
#guard rulebook.chapters.map (·.title)
  == [
    "Writing a rulebook", "Actions, events, rules and laws", "Using a rulebook",
    "Rulebook composition", "Combining rules", "Evidence",
    "Running a script", "Exploring behaviour", "Building scenarios", "Talking to a driver",
    "The reading edition and the driver", "From scenario to script",
    "Domain validation", "A complete example", "Taking actions together", "Names and identities",
    "What counts as agreement", "Generating a driver", "Reading checked statements",
    "Lifecycles", "Relationships", "Laws derived from a domain"
  ]
def contents := Composition.describe rulebook.chapters
private def assemblyFailure (source : Name) : Option (List String) := do
  let law ← Composition.assemblyLaws.find? (·.source == some source)
  return [law.title]

#guard (Composition.checkAssembly assembly.inScope contents).toOption == some []
#guard (assemblyFailure ``Composition.uniqueNames).any fun expected =>
  (Composition.checkAssembly assembly.inScope (contents ++ contents)).toOption == some expected
#guard (assemblyFailure ``Composition.preservesTitles).any fun expected =>
  (Composition.checkAssembly assembly.inScope contents.tail).toOption == some expected
#guard Composition.assemblyRules.permits assembly contents
#guard Composition.assemblyRules.permits assembly contents.reverse
#guard ! Composition.assemblyRules.permits assembly contents.tail
#guard ! Composition.assemblyRules.permits assembly (contents ++ contents)
#guard ! Composition.assemblyRules.permits assembly
  (contents.map fun c => { c with parent := none })
#guard ! Composition.assemblyRules.permits assembly
  (contents.map fun c => { c with title := "Changed" })
#guard ! Composition.assemblyRules.permits assembly (⟨`ReglurSpec.Extra, none, "Extra"⟩ :: contents)
#guard rulebook.ownerOf ``Validation.missingField == some `ReglurSpec.Validation
#guard rulebook.ownerOf ``Validation.Relationships.Endpoints.missingSource
  == some `ReglurSpec.Validation.Relationships
#guard rulebook.ownerOf ``reordered == none

-- Check the final namespace, including declarations added after the examples.
example : (describe_domain% ReglurSpec) = ourDomain := by decide

end ReglurSpec
