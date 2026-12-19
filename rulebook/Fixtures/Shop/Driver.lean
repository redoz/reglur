import Reglur
import Fixtures.Shop.Domain
import DriverProtocol

/-!
# Reglur as the system under test

Only the data on the wire is shared with the rulebook. Every answer comes
from an actual `domain_valid%` expression compiled by Reglur.
-/

open Lean ShopFixture

namespace Subject

@[entity number]
structure Order where
  number : Nat
deriving DecidableEq, ToJson, FromJson

attribute [entity id] ShopFixture.Line

@[domain]
structure Shop where
  orders : List Order
  lines : List Line
deriving ToJson, FromJson

@[relationship (per line := .any) (per order := .any)]
def unrestricted (line : Line) (order : Order) : Prop :=
  line.orderNumber = order.number

@[relationship .manyToOne]
def attached (line : Line) (order : Order) : Prop :=
  line.orderNumber = order.number

@[relationship (per line := .exactly 1) (per order := .between 1 20)]
def bounded (line : Line) (order : Order) : Prop :=
  line.orderNumber = order.number

instance (line : Line) (order : Order) : Decidable (attached line order) := by
  unfold attached
  infer_instance

instance (line : Line) (order : Order) : Decidable (bounded line order) := by
  unfold bounded
  infer_instance

/-- Independently of the runner, prove two properties of the generated claims. -/
theorem unrestricted_adds_nothing (shop : Shop) :
    domain_valid% shop [unrestricted] ↔ domain_valid% shop [] := by
  rfl

theorem stricter_implies_attached (shop : Shop) :
    domain_valid% shop [bounded] → domain_valid% shop [attached] := by
  intro valid
  exact valid.1

def orders : Reglur.Observer Shop Shop where
  name := "orders"
  sees := id

def derived : List Reglur.Law := domain_laws% orders [bounded]

def violations (shop : Shop) : Except String (List String) := do
  let seen : Reglur.Seen :=
    { action := none, returned := .null, announced := .null, before := [],
      after := [(orders.name, toJson shop)] }
  let mut broken := []
  for ⟨title, check, _⟩ in derived do
    match ← check seen with
    | some true => pure ()
    | some false => broken := title :: broken
    | none => throw s!"{title} skipped the snapshot"
  return broken.reverse

def validate (snapshot : Snapshot) (ignoreBounds : Bool) : Except String Verdicts := do
  let shop : Shop := ⟨snapshot.orders.map Order.mk, snapshot.lines⟩
  let check := fun s : Shop =>
    if ignoreBounds then decide (domain_valid% s [attached])
    else decide (domain_valid% s [bounded])
  return {
    violations := ← violations shop
    keysOnly := decide (domain_valid% shop [])
    unrestricted := decide (domain_valid% shop [unrestricted])
    everyLineHasAnOrder := decide (domain_valid% shop [attached])
    oneToTwenty := check shop
    ordersReversed := check { shop with orders := shop.orders.reverse }
    linesReversed := check { shop with lines := shop.lines.reverse }
    pricesChanged := check { shop with lines := shop.lines.map fun l => { l with price := l.price + 1 } } }

end Subject

def main (args : List String) : IO Unit :=
  DriverProtocol.serve "shop" fun shop => Subject.validate shop (args == ["--ignore-bounds"])
