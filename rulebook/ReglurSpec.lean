import ReglurSpec.Validation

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

declare_rulebook "Reglur" where
  laws := laws

-- Check the final namespace, including declarations added after the examples.
example : (describe_domain% ReglurSpec) = ourDomain := by decide

end ReglurSpec
