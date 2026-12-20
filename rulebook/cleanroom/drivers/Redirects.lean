import Reglur

namespace Redirects

structure Destination (α : Type) where
  target : α

inductive Page where
  | redirect (destination : Destination Page)

structure Model where
  ready : Bool := true
deriving DecidableEq

@[action]
def Model.openPage (m : Model) (item : Nat) : Reglur.Outcome Model Nat Page :=
  ⟨item, [], m⟩

declare_actions
declare_rulebook "Redirects"
end Redirects
