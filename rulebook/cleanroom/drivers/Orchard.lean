import Reglur

namespace Orchard

inductive Plant where
  | seed
  | cutting (parent : Plant) (year : Nat)
deriving DecidableEq, Repr, Inhabited

structure Model where
  planted : Bool := false
deriving DecidableEq

@[action]
def Model.plant (m : Model) (item : Plant) : Reglur.Outcome Model Plant Plant :=
  ⟨item, [item], m⟩

declare_actions
declare_rulebook "Orchard"

def samples : List Plant :=
  [.seed, .cutting .seed 2020, .cutting (.cutting .seed 2022) 2023]
end Orchard
