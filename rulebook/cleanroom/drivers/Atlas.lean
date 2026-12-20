import Reglur

namespace Atlas

inductive UnitKind where
  | metre | nautical_mile
deriving DecidableEq, Repr, Inhabited

structure Point where
  east : Int
  north : Int
  altitude : Option Int
deriving DecidableEq, Repr, Inhabited

inductive Mark where
  | missing
  | pin (atPoint : Point) (labels : List String)
  | route (stops : List (Option Point)) (unit : UnitKind)
deriving DecidableEq, Repr, Inhabited

structure MapSheet where
  sheet_no : Nat
  visible : Bool
  legend : Option Mark
  rows : List (List Mark)
deriving DecidableEq, Repr, Inhabited

structure Model where
  opened : Bool := false
deriving DecidableEq

@[action]
def Model.copySheet (_ : Model) (item : MapSheet) : Reglur.Outcome Model MapSheet MapSheet :=
  ⟨item, [item], ⟨true⟩⟩

declare_actions
declare_rulebook "Atlas"

def samples : List MapSheet :=
  [⟨0, false, none, []⟩,
   ⟨7, true, some .missing, [[], [.missing, .missing]]⟩,
   ⟨2147483647, true, some (.pin ⟨-2147483648,2147483647,some 0⟩ ["Höfn", "港", "🚢"]),
    [[.route [some ⟨-2,3,none⟩, none, some ⟨0,0,some (-1)⟩] .nautical_mile],
     [.pin ⟨1,2,none⟩ ["line\nbreak", "\"\\", "\t"], .route [] .metre]]⟩]
end Atlas
