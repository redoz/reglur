import Reglur

namespace Nursery

inductive Canopy where
  | bud
  | fork (branches : List Canopy) (tip : Option Canopy)
deriving Repr, Inhabited

def samples : List Canopy :=
  [.bud, .fork [] none, .fork [.bud, .bud] (some (.fork [] none))]

structure Model where
  openForVisits : Bool := true
deriving DecidableEq

@[action]
def Model.showTree (m : Model) (item : Nat) : Reglur.Outcome Model Canopy Canopy :=
  let tree := samples[item]?.getD .bud
  ⟨tree, [tree], m⟩

declare_actions
declare_rulebook "Nursery"
end Nursery
