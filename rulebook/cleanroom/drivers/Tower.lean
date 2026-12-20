import Reglur

namespace Tower

inductive Level : Nat → Type where
  | ground {n} : Level n
  | above {n} (next : Level (n + 1)) : Level n

structure Model where
  ready : Bool := true
deriving DecidableEq

@[action]
def Model.count (m : Model) (item : Nat) : Reglur.Outcome Model Nat (Level 0) :=
  ⟨item, [], m⟩

declare_actions
declare_rulebook "Tower"
end Tower
