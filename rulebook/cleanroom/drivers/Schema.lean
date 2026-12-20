import Reglur

namespace Schema

structure «struct» where
  «namespace» : String
  «use» : Bool
deriving DecidableEq, Repr, Inhabited

structure Model where
  edited : Bool := false
deriving DecidableEq

@[action]
def Model.«return» (m : Model) («struct» : «struct») :
    Reglur.Outcome Model Schema.«struct» Schema.«struct» :=
  ⟨«struct», [«struct»], m⟩

declare_actions
declare_rulebook "Schema"
end Schema
