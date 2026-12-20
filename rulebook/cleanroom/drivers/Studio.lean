import Reglur

namespace Studio

inductive Finish where
  | matt | highGloss
deriving DecidableEq, Repr, Inhabited

inductive Ink where
  | clear
  | RGBColor (redLevel greenLevel blueLevel : Nat)
deriving DecidableEq, Repr, Inhabited

structure Swatch where
  «type» : Finish
  «class» : String
  layers : List Ink
  offset : Option Int
deriving DecidableEq, Repr, Inhabited

structure Model where
  count : Nat := 0
deriving DecidableEq

@[action]
def Model.copySwatch (m : Model) (item : Swatch) : Reglur.Outcome Model Swatch Swatch :=
  ⟨item, [item], ⟨m.count + 1⟩⟩

declare_actions
declare_rulebook "Studio"

def samples : List Swatch :=
  [⟨.matt, "paper", [], some (-2)⟩,
   ⟨.highGloss, "film", [.clear, .RGBColor 2 3 4], none⟩]
end Studio
