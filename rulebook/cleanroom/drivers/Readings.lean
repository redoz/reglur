import Reglur

namespace Readings

structure Series (F : Type → Type) (α : Type) where
  readings : F α

variable {F : Type → Type} {α : Type}
instance [DecidableEq (F α)] : DecidableEq (Series F α) :=
  fun ⟨a⟩ ⟨b⟩ => decidable_of_iff (a = b) (by simp)
instance [Repr (F α)] : Repr (Series F α) := ⟨fun s => reprPrec s.readings⟩
instance [Inhabited (F α)] : Inhabited (Series F α) := ⟨⟨default⟩⟩

structure Tagged (κ α : Type) where
  key : κ
  value : α
deriving DecidableEq, Repr, Inhabited

structure Station where
  history : Series List Nat
  latest : Series Option Nat
  sensor : Series (Tagged String) Bool
deriving DecidableEq, Repr, Inhabited

structure Model where
  active : Bool := true
deriving DecidableEq

@[action]
def Model.submit (m : Model) (item : Station) : Reglur.Outcome Model Station Station :=
  ⟨item, [item], m⟩

declare_actions
declare_rulebook "Readings"

def samples : List Station :=
  [⟨⟨[]⟩, ⟨none⟩, ⟨⟨"north", false⟩⟩⟩,
   ⟨⟨[1, 0]⟩, ⟨some 0⟩, ⟨⟨"south", true⟩⟩⟩]
end Readings
