import Reglur

namespace Dispatch

inductive Address where
  | depot
  | locker (code : String)
deriving DecidableEq, Repr, Inhabited

structure Stop where
  address : Address
  reference : Option String
  crates : List Nat
deriving DecidableEq, Repr, Inhabited

inductive Delivery where
  | cancelled
  | delivery (first : Stop) (nextStops : Option (List Stop))
  | rerouted (destinations : List Address)
deriving DecidableEq, Repr, Inhabited

structure Model where
  ready : Bool := true
deriving DecidableEq

@[action]
def Model.copyDelivery (m : Model) (item : Delivery) : Reglur.Outcome Model Delivery Delivery :=
  ⟨item, [item], m⟩

declare_actions
declare_rulebook "Dispatch"

def samples : List Delivery :=
  [.cancelled,
   .delivery ⟨.depot, none, []⟩ none,
   .delivery ⟨.locker "01", some "", [3,3]⟩ (some []),
   .delivery ⟨.depot, some "🚲", [0]⟩ (some [⟨.locker "A", none, [4,2]⟩]),
   .rerouted [.locker "01", .depot, .locker "01"]]
end Dispatch
