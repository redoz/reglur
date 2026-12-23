import ReglurSpec.Validation
import ReglurSpec.Decisions
import ReglurSpec.Laws
import ReglurSpec.Evidence
import ReglurSpec.Edition
import ReglurSpec.Behaviour
import ReglurSpec.Vocabulary
import ReglurSpec.Snapshots
import ReglurSpec.Commands
import ReglurSpec.Search
import ReglurSpec.Language
import ReglurSpec.Concurrency
import ReglurSpec.Lockers
import ReglurSpec.Worked
import ReglurSpec.Processes

namespace ReglurSpec

open Lean

deriving instance Lean.FromJson for Action

def validationChecks := Validation.rules.laws fun seen => do
  let some json := seen.action | return none
  let Action.validate book ← fromJson? json | return none
  return some (book, ← fromJson? seen.returned)

def decisionChecks := Decisions.rules.laws fun seen => do
  let some json := seen.action | return none
  let Action.resolve requirements ← fromJson? json | return none
  return some (⟨requirements⟩, ← fromJson? seen.returned)

def publicationChecks := Commands.publicationRules.laws fun seen => do
  let some json := seen.action | return none
  let Action.publish format ← fromJson? json | return none
  return some (⟨format⟩, ← fromJson? seen.returned)

def scenarioChecks := Commands.scenarioRules.laws fun seen => do
  let some json := seen.action | return none
  let Action.runScenario total ← fromJson? json | return none
  return some (⟨total⟩, ← fromJson? seen.returned)

def lawChecks := Commands.lawRules.laws fun seen => do
  let some json := seen.action | return none
  let Action.checkLaw total ← fromJson? json | return none
  return some (⟨total⟩, ← fromJson? seen.returned)

namespace Validation.Relationships.Endpoints

open Reglur.Scenario

@[scenario "Reglur rejects an optional relationship with an unknown source.", illustrates [endpoints]]
def missingSource : Scenario Unit := do
  let broken := ourDomain.relationships.map fun r =>
    { r with source := "Unknown", perSource := ⟨0, none⟩ }
  let response ← validate { ourDomain with relationships := broken }
  expect response = .rejected

end Validation.Relationships.Endpoints

def assembly : Composition.Assembly :=
  ⟨`ReglurSpec, Composition.describe declared_chapters%⟩

declare_rulebook "Reglur" where
  sourceLink := fun s => Reglur.generatorRevision.map fun rev => s.github "redoz/reglur" rev "rulebook"
  laws := validationChecks ++ decisionChecks ++ publicationChecks ++ scenarioChecks ++ lawChecks

#eval rulebook.check
run_meta Publication.English.checkPreview rulebook.catalog
#guard rulebook.rulesBreakLaws.isEmpty
#eval show IO Unit from do
  if let .error reason := inspectEdition rulebook then throw (IO.userError reason)
  let missingSteps := { rulebook with vocabulary := some "{\"actions\":[]}" }
  let .error "publication disagrees with declarations" := inspectEdition missingSteps |
    throw (IO.userError "the driver vocabulary lost its actions without breaking the publication rules")

-- A driver check must have a readable counterpart in our own published book.
-- Match by declaration, so reusing a title cannot hide a missing rule.
private def hasReading (catalog : Array Json) (name : Name) : Bool :=
  catalog.any fun entry =>
    entry.getObjValD "id" == .str name.toString &&
    entry.getObjValD "kind" == .str "rule" &&
    (entry.getObjValD "reading").getArr?.toOption.any (!·.isEmpty)

private def checkedRules := rulebook.laws.filterMap (·.source)

#guard ((Json.parse rulebook.catalog).bind Json.getArr?).toOption.any fun catalog =>
  checkedRules.all (hasReading catalog)

-- Check the published links themselves. Placement is an assumption of the
-- uniqueness proof; neither it nor the build-only law is a driver check.
private def published (catalog : Array Json) (name : Name) : Evidence.Links :=
  let linked := fun kind => catalog.any fun entry =>
    entry.getObjValD "kind" == .str kind &&
    (entry.getObjValD "targets").getArr?.toOption.any (·.contains (.str name.toString))
  ⟨linked "scenario", rulebook.laws.any (·.source == some name), linked "proof"⟩

#guard ((Json.parse rulebook.catalog).bind Json.getArr?).toOption.any fun catalog =>
  let sources := fun name => Evidence.Sources.mk name [``Decisions.conflict] [``Decisions.conflict]
    [``Decisions.conflict, ``Composition.uniqueNames]
  [``Decisions.conflict, ``Composition.uniqueNames, ``Composition.placeChapters].all fun name =>
    Evidence.rules.permits (sources name) (published catalog name)

-- A chapter is a place to find a requirement, not a filter on its behaviour.
#guard rulebook.chapters.map (·.title) ==
  ["Writing a rulebook", "Actions, events, rules and laws", "Using a rulebook", "Rulebook composition", "Combining rules", "Evidence",
   "Running a script", "Exploring behaviour", "Building scenarios", "Talking to a driver", "The reading edition and the driver", "From scenario to script",
   "Domain validation", "A complete example", "Taking actions together", "Names and identities",
    "What counts as agreement", "Generating a driver", "Reading checked statements",
    "Lifecycles", "Relationships", "Laws derived from a domain"]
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
#guard !Composition.assemblyRules.permits assembly contents.tail
#guard !Composition.assemblyRules.permits assembly (contents ++ contents)
#guard !Composition.assemblyRules.permits assembly (contents.map fun c => { c with parent := none })
#guard !Composition.assemblyRules.permits assembly (contents.map fun c => { c with title := "Changed" })
#guard !Composition.assemblyRules.permits assembly (⟨`ReglurSpec.Extra, none, "Extra"⟩ :: contents)
#guard rulebook.ownerOf ``Validation.missingField == some `ReglurSpec.Validation
#guard rulebook.ownerOf ``Validation.Relationships.Endpoints.missingSource ==
  some `ReglurSpec.Validation.Relationships
#guard rulebook.ownerOf ``reordered == none

-- Check the final namespace, including declarations added after the examples.
example : (describe_domain% ReglurSpec) = ourDomain := by decide

end ReglurSpec
