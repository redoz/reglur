import Reglur

namespace Weir

inductive Gate where
  | openGate | closed
deriving DecidableEq, Repr, Inhabited

structure Reading where
  gate : Gate
  level : Nat
deriving DecidableEq, Repr

structure Model where
  gate : Gate := .closed

@[action] def Model.setGate (_ : Model) (gate : Gate) :
    Reglur.Outcome Model Reading String :=
  ⟨⟨gate, 7⟩, [], ⟨gate⟩⟩

declare_actions
declare_rulebook "River station"
end Weir
