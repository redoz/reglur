import Reglur

namespace Amendment

structure Change where
  amount : Option (Option Nat)
deriving DecidableEq, Repr, Inhabited

structure Model where
  edited : Bool := false
deriving DecidableEq

@[action]
def Model.edit (m : Model) (item : Change) : Reglur.Outcome Model Change Change :=
  ⟨item, [item], m⟩

declare_actions
declare_rulebook "Amendment"
end Amendment
