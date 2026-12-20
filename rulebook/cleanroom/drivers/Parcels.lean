import Reglur

namespace Parcels

structure Label where
  zone : String
  priority : Option Nat
deriving DecidableEq, Repr, Inhabited

instance : Lean.ToJson Label where
  toJson label := Lean.Json.mkObj [
    ("priority", Lean.toJson label.priority),
    ("zone", Lean.toJson label.zone)]

structure Shipment where
  labels : List Label
deriving DecidableEq, Repr, Inhabited

structure Model where
  ready : Bool := true
deriving DecidableEq

@[action]
def Model.send (m : Model) (item : Shipment) : Reglur.Outcome Model Shipment Shipment :=
  ⟨item, [item], m⟩

declare_actions
declare_rulebook "Parcels"

def samples : List Shipment :=
  [⟨[]⟩, ⟨[⟨"east", none⟩, ⟨"west", some 0⟩]⟩]
end Parcels
