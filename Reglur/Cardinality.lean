/-!
# How many matches each entity must have

The predicate says which pairs match. The bounds apply to each member of
one collection, including members for which the predicate never holds.
-/

namespace Reglur.Domain

structure Bounds where
  lower : Nat
  upper : Option Nat
deriving Inhabited, BEq, Repr

def Bounds.accepts (bounds : Bounds) (count : Nat) : Bool :=
  bounds.lower ≤ count && bounds.upper.all (count ≤ ·)

variable {α β : Type}

private def checkCounts
    (bounds : Bounds)
    (rel : α → β → Prop) [∀ x y, Decidable (rel x y)]
    (sources : List α) (targets : List β)
    : Bool :=
  sources.all fun x => bounds.accepts (targets.countP fun y => decide (rel x y))

open scoped Classical in
/--
Every source has the required number of targets. The proposition can
also be stated for relations for which we have no decision procedure.
-/
def CountsWithin (bounds : Bounds) (rel : α → β → Prop) (sources : List α) (targets : List β)
    : Prop :=
  checkCounts bounds rel sources targets = true

instance
    (bounds : Bounds)
    (rel : α → β → Prop) [d : ∀ x y, Decidable (rel x y)]
    (sources : List α) (targets : List β)
    : Decidable (CountsWithin bounds rel sources targets) := by
  apply decidable_of_iff (checkCounts bounds rel sources targets = true)
  unfold CountsWithin
  rw [Subsingleton.elim (fun x y => Classical.propDecidable (rel x y)) d]

end Reglur.Domain
