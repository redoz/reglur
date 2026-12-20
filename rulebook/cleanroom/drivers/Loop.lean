import Reglur

namespace Loop

mutual
  inductive Route where
    | travel (leg : Leg)
  inductive Leg where
    | via (port : String) (next : Route)
end

structure Model where
  ready : Bool := true
deriving DecidableEq

@[action]
def Model.plan (m : Model) (item : Nat) : Reglur.Outcome Model Nat Route :=
  ⟨item, [], m⟩

declare_actions
declare_rulebook "Loop"
end Loop
