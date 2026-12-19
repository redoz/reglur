import Reglur

/-!
# The domain of Reglur

An entity definition has an identity of its own: its qualified name. The
field it names as the identity of its instances is a different thing.
For example, `ReglurSpec.EntityDefinition` identifies its instances by `name`.
-/

namespace ReglurSpec

open Lean

@[value]
structure Cardinality where
  minimum : Nat
  maximum : Option Nat
deriving Repr, DecidableEq, Inhabited, ToJson, FromJson, ToExpr

@[entity name]
structure EntityDefinition where
  name : String
  fields : List String
  identity : String
deriving Repr, DecidableEq, Inhabited, ToJson, FromJson, ToExpr

@[entity name]
structure RelationshipDefinition where
  name : String
  source : String
  target : String
  perSource : Cardinality
  perTarget : Cardinality
deriving Repr, DecidableEq, Inhabited, ToJson, FromJson, ToExpr

@[relationship .manyToOne]
def sourceEntity (relationship : RelationshipDefinition) (entity : EntityDefinition) : Prop :=
  relationship.source = entity.name

@[relationship .manyToOne]
def targetEntity (relationship : RelationshipDefinition) (entity : EntityDefinition) : Prop :=
  relationship.target = entity.name

instance (r : RelationshipDefinition) (e : EntityDefinition) : Decidable (sourceEntity r e) :=
  inferInstanceAs (Decidable (r.source = e.name))

instance (r : RelationshipDefinition) (e : EntityDefinition) : Decidable (targetEntity r e) :=
  inferInstanceAs (Decidable (r.target = e.name))

/-- The part of a rulebook we can describe so far. -/
@[domain]
structure DomainDefinition where
  entities : List EntityDefinition
  relationships : List RelationshipDefinition
deriving Repr, DecidableEq, Inhabited, ToJson, FromJson, ToExpr

@[action "check the domain {book}"]
structure Validate where
  book : DomainDefinition

end ReglurSpec
