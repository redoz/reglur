import Validation.Verdicts
import DriverProtocol

/-!
Reglur is the system under test. Compare the course relationship with
two weaker selections over the same records.
-/
namespace Subject
open Courses Lean

@[relationship (per seat := .any) (per order := .any)]
def unrestricted (seat : Seat) (order : Order) : Prop := belongsTo seat order

@[relationship .manyToOne]
def attached (seat : Seat) (order : Order) : Prop := belongsTo seat order

instance (seat : Seat) (order : Order) : Decidable (attached seat order) :=
  inferInstanceAs (Decidable (belongsTo seat order))

theorem unrestricted_adds_nothing (r : Register)
    : domain_valid% r [unrestricted] ↔ domain_valid% r [] :=
  Iff.rfl

theorem stricter_implies_attached (r : Register)
    : domain_valid% r [belongsTo] → domain_valid% r [attached] := fun h =>
  h.1

def violations (r : Register) : Except String (List String) := do
  let seen : Reglur.Seen := {
    action := none
    returned := .null
    announced := .null
    before := []
    after := [(orders.name, toJson r)]
  }
  let mut broken := []
  for law in domain_laws% orders [belongsTo] do
    match ← law.check seen with
    | some true => pure ()
    | some false => broken := law.title :: broken
    | none => throw s!"{law.title} skipped the snapshot"
  return broken.reverse

def validate (r : Register) (ignoreBounds : Bool) : Except String Validation.Verdicts := do
  let check := fun s : Register =>
    if ignoreBounds then
      decide (domain_valid% s [attached])
    else
      decide (domain_valid% s [belongsTo])
  return {
    violations := ← violations r
    keysOnly := decide (domain_valid% r [])
    unrestricted := decide (domain_valid% r [unrestricted])
    everySeatHasAnOrder := decide (domain_valid% r [attached])
    oneToTwenty := check r
    ordersReversed := check { r with orders := r.orders.reverse }
    seatsReversed := check { r with seats := r.seats.reverse }
    pricesChanged := check { r with seats := r.seats.map fun s => { s with price := s.price + 1 } }
  }

end Subject

def main (args : List String) : IO Unit :=
  DriverProtocol.serve "register" fun r => Subject.validate r (args == ["--ignore-bounds"])
