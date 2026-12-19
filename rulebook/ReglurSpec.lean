import ReglurSpec.Validation
import ReglurSpec.Decisions
import ReglurSpec.Laws

namespace ReglurSpec

open Lean

/-- Check the answer against the declaration supplied to the validator. -/
def law (title : String) (holds : DomainDefinition → Bool → Bool) : Reglur.Law :=
  (title, fun seen => do
    let some action := seen.action | return none
    let book ← (← action.getObjVal? "validate").getObjValAs? DomainDefinition "book"
    return some (holds book (← fromJson? seen.returned)))

def laws : List Reglur.Law := [
  law "an accepted entity names an existing identity field" fun book accepted =>
    !accepted || book.entities.all fun entity => entity.fields.contains entity.identity,
  law "both ends of an accepted relationship name entities" fun book accepted =>
    let names := book.entities.map (·.name)
    !accepted || book.relationships.all fun r => names.contains r.source && names.contains r.target,
  law "a minimum cannot exceed its maximum at either end" fun book accepted =>
    !accepted || book.relationships.all fun r =>
      decide (r.perSource.possible ∧ r.perTarget.possible),
  law "a well-formed domain is accepted" fun book accepted =>
    !decide book.wellFormed || accepted
]

namespace Validation.Relationships.Endpoints

open Reglur.Scenario

@[scenario "a relationship needs its source even if it allows zero matches"]
def missingSource : Scenario Unit := do
  let broken := ourDomain.relationships.map fun r =>
    { r with source := "Unknown", perSource := ⟨0, none⟩ }
  let accepted ← validate { ourDomain with relationships := broken }
  expect accepted = false

end Validation.Relationships.Endpoints

def assembly : Composition.Assembly :=
  ⟨`ReglurSpec, Composition.describe declared_chapters%⟩

declare_rulebook "Reglur" where
  laws := laws

-- A chapter is a place to find a requirement, not a filter on its behaviour.
#guard rulebook.chapters.map (·.title) ==
  ["Rulebook composition", "Combining rules", "Domain validation", "Relationships"]
def contents := Composition.describe rulebook.chapters
#guard (Composition.checkAssembly assembly.inScope contents).toOption == some []
#guard (Composition.checkAssembly assembly.inScope (contents ++ contents)).toOption ==
  some ["table of contents: Chapter names are unique"]
#guard (Composition.checkAssembly assembly.inScope contents.tail).toOption ==
  some ["table of contents: Assembly preserves every declared chapter title"]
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
