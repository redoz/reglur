import Reglur

namespace Transform

structure Result (F : Type → Type) where
  value : F Nat

structure Model where
  ready : Bool := true
deriving DecidableEq

@[action]
def Model.record (m : Model) (item : Nat) :
    Reglur.Outcome Model Nat (Result (fun α => List (Option α))) :=
  ⟨item, [], m⟩

declare_actions
declare_rulebook "Transform"
end Transform
