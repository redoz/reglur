import ReglurSpec.Domain
import DriverProtocol

/-!
Use the registered relationships to check the definition's own references
and keys. Use the same identity and bounds checks as the attribute handlers.
The driver never imports `ReglurSpec.Validation` or its prediction.
-/

open ReglurSpec Reglur.Domain

def checkBounds (c : Cardinality) : Bool :=
  (Bounds.mk c.minimum c.maximum).wellFormed

def validateDefinition (book : DomainDefinition) : Bool :=
  decide (domain_valid% book [sourceEntity, targetEntity]) &&
  book.entities.all (fun e => hasIdentityField e.fields.toArray e.identity) &&
  book.relationships.all (fun r => checkBounds r.perSource && checkBounds r.perTarget)

def main : IO Unit :=
  DriverProtocol.serve "book" fun book => Except.ok (validateDefinition book)
