import ReglurSpec.Inspect

namespace ReglurSpec

/-- The requirements for a well-formed domain, independent of the validator. -/
def Cardinality.possible (bound : Cardinality) : Prop :=
  bound.minimum ≤ bound.maximum.getD bound.minimum

instance (bound : Cardinality) : Decidable bound.possible := by
  unfold Cardinality.possible
  infer_instance

def DomainDefinition.wellFormed (book : DomainDefinition) : Prop :=
  let names := book.entities.map (·.name)
  names.Nodup ∧ (book.relationships.map (·.name)).Nodup ∧
  (∀ entity ∈ book.entities, entity.identity ∈ entity.fields) ∧
  (∀ r ∈ book.relationships, r.source ∈ names ∧ r.target ∈ names ∧
    r.perSource.possible ∧ r.perTarget.possible)

instance (book : DomainDefinition) : Decidable book.wellFormed := by
  unfold DomainDefinition.wellFormed
  infer_instance

def ourDomain : DomainDefinition := describe_domain% ReglurSpec

-- A successful check of an empty registry would tell us nothing.
theorem describes_itself :
    (ourDomain.entities.map (·.name)).contains "ReglurSpec.EntityDefinition" ∧
    (ourDomain.relationships.map (·.name)).contains "ReglurSpec.sourceEntity" ∧
    (ourDomain.relationships.map (·.name)).contains "ReglurSpec.targetEntity" := by decide

theorem our_domain_is_well_formed : ourDomain.wellFormed := by decide

structure Model where
deriving DecidableEq

@[action "check the domain {book}"]
def Model.validate (model : Model) (book : DomainDefinition) : Reglur.Outcome Model Bool Reglur.Silent :=
  { model, returned := decide book.wellFormed, announced := [] }

declare_actions

open Reglur.Scenario

@[scenario "Reglur's own domain satisfies the requirements it sets for every domain"]
def selfValidation : Scenario Unit := do
  let accepted ← validate ourDomain
  expect accepted = true

@[scenario "an identity must name a field of the entity"]
def missingField : Scenario Unit := do
  let broken := ourDomain.entities.map fun e => { e with identity := "missing" }
  let accepted ← validate { ourDomain with entities := broken }
  expect accepted = false

@[scenario "a relationship cannot refer to an undeclared entity"]
def missingTarget : Scenario Unit := do
  let broken := ourDomain.relationships.map fun r => { r with target := "Unknown" }
  let accepted ← validate { ourDomain with relationships := broken }
  expect accepted = false

@[scenario "a minimum may equal its maximum but cannot exceed it"]
def conflictingBounds : Scenario Unit := do
  let change := fun minimum => ourDomain.relationships.map fun r =>
    { r with perSource := ⟨minimum, some 1⟩ }
  let equal ← validate { ourDomain with relationships := change 1 }
  expect equal = true
  let inverted ← validate { ourDomain with relationships := change 2 }
  expect inverted = false

@[scenario "declaration order does not matter"]
def reordered : Scenario Unit := do
  let accepted ← validate { entities := ourDomain.entities.reverse,
                             relationships := ourDomain.relationships.reverse }
  expect accepted = true

@[scenario "two entity declarations cannot share a name"]
def repeatedEntity : Scenario Unit := do
  let accepted ← validate { ourDomain with entities := ourDomain.entities ++ ourDomain.entities }
  expect accepted = false

@[scenario "two relationship declarations cannot share a name"]
def repeatedRelationship : Scenario Unit := do
  let accepted ← validate { ourDomain with relationships :=
    ourDomain.relationships ++ ourDomain.relationships }
  expect accepted = false

@[scenario "a relationship needs its source even if it allows zero matches"]
def missingSource : Scenario Unit := do
  let broken := ourDomain.relationships.map fun r =>
    { r with source := "Unknown", perSource := ⟨0, none⟩ }
  let accepted ← validate { ourDomain with relationships := broken }
  expect accepted = false

@[scenario "bounds at the target end must be possible too"]
def conflictingTarget : Scenario Unit := do
  let broken := ourDomain.relationships.map fun r => { r with perTarget := ⟨1, some 0⟩ }
  let accepted ← validate { ourDomain with relationships := broken }
  expect accepted = false

end ReglurSpec
