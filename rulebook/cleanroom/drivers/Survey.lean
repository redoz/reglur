import Reglur

namespace Survey

structure Plot where
  readings : Option (List (Option Int))
  notes : List (Option (List (Option String)))
deriving DecidableEq, Repr, Inhabited

structure Model where
  visited : Bool := false
deriving DecidableEq

@[action]
def Model.visit (m : Model) (item : Plot) : Reglur.Outcome Model Plot Plot :=
  ⟨item, [item], m⟩

declare_actions
declare_rulebook "Survey"

def samples : List Plot :=
  [⟨none, []⟩, ⟨some [], [none, some []]⟩,
   ⟨some [none, some 0, some (-3)], [some [none, some "", some "soil"]]⟩]
end Survey
