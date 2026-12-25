import Reglur

/-!
# The domain of Reglur

The qualified name identifies the entity definition.
The key field identifies each instance of the entity.
For example, `ReglurSpec.EntityDefinition` identifies its instances by `name`.
-/

namespace ReglurSpec

open Lean

@[value]
structure Cardinality where
  minimum : Nat
  maximum : Option Nat
deriving Repr, DecidableEq, Inhabited, ToJson, FromJson, ToExpr

/--
An entity represents something that can change while retaining its identity.
For example, an account keeps its account number when its balance changes.
-/
@[entity name]
structure EntityDefinition where
  name : String
  fields : List String
  identity : String
deriving Repr, DecidableEq, Inhabited, ToJson, FromJson, ToExpr

/--
A relationship connects instances of two entities. Each direction has its own bounds.
For example, each account can have one owner while a customer can own several accounts.
-/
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

/-- Each relationship names one target entity. The source and target can name the same entity. -/
@[relationship .manyToOne]
def targetEntity (relationship : RelationshipDefinition) (entity : EntityDefinition) : Prop :=
  relationship.target = entity.name

instance (r : RelationshipDefinition) (e : EntityDefinition) : Decidable (sourceEntity r e) :=
  inferInstanceAs (Decidable (r.source = e.name))

instance (r : RelationshipDefinition) (e : EntityDefinition) : Decidable (targetEntity r e) :=
  inferInstanceAs (Decidable (r.target = e.name))

/-- A domain definition lists the entities and relationships in a rulebook. -/
@[domain]
structure DomainDefinition where
  entities : List EntityDefinition
  relationships : List RelationshipDefinition
deriving Repr, DecidableEq, Inhabited, ToJson, FromJson, ToExpr

inductive Response where
  | accepted
  | rejected
  | includeChapter
  | omitChapter
  | conflict
  | ambiguous
  | htmlReport
  | typstSource
  | scenarioPassed
  | scenarioFailed
  | lawKept
  | lawBroken
deriving Repr, DecidableEq, ToJson, FromJson

namespace Validation
chapter "Domain validation" where
  description := "Reglur checks the declarations before it checks any records."

@[action "validate the domain"]
structure Validate where
  book : DomainDefinition

namespace Relationships
chapter "Relationships" where
  description := "If the minimum is zero, an entity can have no matches. The author must still declare the entity."
end Relationships
end Validation

namespace Decisions
chapter "Combining rules" where
  description := "To decide whether to include a chapter, consider both inclusion and omission. Each selected requirement must hold, regardless of its position."

inductive Requirement where
  | includeChapter
  | omitChapter
deriving Repr, DecidableEq, Inhabited, ToJson, FromJson

@[action "combine the chapter requirements"]
structure Resolve where
  requirements : List Requirement
end Decisions

namespace Commands

inductive Format where
  | html
  | typst
deriving Repr, DecidableEq, ToJson, FromJson

/--
Generate a standalone edition of the online course rulebook. The Typst edition is source ready for typesetting.
-/
@[action "generate a report in {format}"]
structure Publish where
  format : Format

/--
Run “Add twice”. A team orders two seats on an online course, then three more. Compare the reported total with the expected five seats.
-/
@[action "run Add twice with final total {finalTotal}"]
structure RunScenario where
  finalTotal : Nat

/--
Check the same observations against the law that the number of seats ordered never decreases. The first total is 2.
-/
@[action "check the order total law with final total {finalTotal}"]
structure CheckLaw where
  finalTotal : Nat

end Commands

end ReglurSpec
