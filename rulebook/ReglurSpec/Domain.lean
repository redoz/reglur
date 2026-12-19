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

/-- Each relationship names one source entity. -/
@[relationship .manyToOne]
def sourceEntity (relationship : RelationshipDefinition) (entity : EntityDefinition) : Prop :=
  relationship.source = entity.name

/-- It also names one target entity. The two ends may name the same entity. -/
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

inductive Response where
  | accepted | rejected
  | includeChapter | omitChapter | conflict | ambiguous
deriving Repr, DecidableEq, ToJson, FromJson

namespace Validation
chapter "Domain validation" where
  description := "Reglur checks the declarations themselves before checking any records."

@[action "validate the domain"]
structure Validate where
  book : DomainDefinition

namespace Relationships
chapter "Relationships" where
  description := "A minimum of zero allows an entity to have no matches. It does not make the entity declaration optional."
end Relationships
end Validation

namespace Decisions
chapter "Combining rules" where
  description := "Should a chapter appear in a book? Consider both answers. Each selected requirement must hold, regardless of its position."

inductive Requirement where
  | includeChapter | omitChapter
deriving Repr, DecidableEq, Inhabited, ToJson, FromJson

@[action "combine the chapter requirements"]
structure Resolve where
  requirements : List Requirement
end Decisions

end ReglurSpec
