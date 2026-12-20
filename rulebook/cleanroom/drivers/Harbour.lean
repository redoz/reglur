import Reglur

namespace Harbour

inductive Átt where
  | norður
  | suður (höfn : String)
deriving DecidableEq, Repr, Inhabited

structure Ferð where
  áfangastaður : Átt
  fjöldi : Nat
  «γραμμήID» : String
  «港» : Bool
deriving DecidableEq, Repr, Inhabited

structure Model where
  ready : Bool := true
deriving DecidableEq

@[action]
def Model.skráFerð (m : Model) (item : Ferð) : Reglur.Outcome Model Ferð Ferð :=
  ⟨item, [item], m⟩

declare_actions
declare_rulebook "Harbour"

def samples : List Ferð :=
  [⟨.norður, 2, "Α", false⟩, ⟨.suður "Höfn", 3, "Β", true⟩]
end Harbour
