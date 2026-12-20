import Reglur

namespace Journeys

mutual
  inductive Route (α : Type) where
    | finish
    | travel (leg : Leg α)
    | pause (rest : Route α)
  inductive Leg (α : Type) where
    | via (port : α) (next : Route α)
end
deriving instance DecidableEq, Repr for Route, Leg
instance : Inhabited (Route α) := ⟨.finish⟩

structure Model where
  ready : Bool := true
deriving DecidableEq

@[action]
def Model.submit (m : Model) (item : Route String) :
    Reglur.Outcome Model (Route String) (Route String) :=
  ⟨item, [item], m⟩

declare_actions
declare_rulebook "Journeys"

def samples : List (Route String) :=
  [.finish, .pause .finish,
   .travel (.via "Dover" (.pause (.travel (.via "Calais" .finish))))]
end Journeys
