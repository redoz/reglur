import Reglur

namespace Endless

inductive Chain (α : Type) where
  | link (value : α) (next : Chain α)
deriving Repr

structure Model where
  ready : Bool := true
deriving DecidableEq

@[action]
def Model.inspect (m : Model) (item : Nat) :
    Reglur.Outcome Model Nat (Chain String) :=
  ⟨item, [], m⟩

declare_actions
declare_rulebook "Endless"
end Endless
