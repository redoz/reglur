import Reglur
import Fixtures.Shop.Domain

/-!
# When is a snapshot valid?

Reglur must check the declared bounds for every entity, including those
with no matches. Each broken promise gets its own name. To make both
directions observable, our example shop requires one to twenty line items
per purchase order, and exactly one purchase order per line item.
-/

namespace ShopFixture

structure Model where
deriving DecidableEq

private def unique (numbers : List Nat) : Bool :=
  numbers.eraseDups.length == numbers.length

def expected (shop : Snapshot) : Verdicts :=
  let distinct := unique shop.orders && unique (shop.lines.map (·.id))
  let owned := shop.lines.all fun line => shop.orders.count line.orderNumber == 1
  let attached := distinct && owned
  let inRange := shop.orders.all fun order =>
    let lines := shop.lines.filter (·.orderNumber == order)
    1 ≤ lines.length && lines.length ≤ 20
  let valid := attached && inRange
  let violations := [
    (unique shop.orders, "orders: Order.number is unique"),
    (unique (shop.lines.map (·.id)), "orders: Line.id is unique"),
    (owned, "orders: bounded requires exactly 1 Order per Line"),
    (inRange, "orders: bounded requires 1 to 20 Line per Order")
  ].filterMap fun (kept, title) => if kept then none else some title
  { keysOnly := distinct, unrestricted := distinct, everyLineHasAnOrder := attached,
    oneToTwenty := valid, ordersReversed := valid, linesReversed := valid, pricesChanged := valid,
    violations }

@[action "validate {shop}"]
def Model.validate (model : Model) (shop : Snapshot) : Reglur.Outcome Model Verdicts Reglur.Silent :=
  { model, returned := expected shop, announced := [] }

declare_actions

open Reglur.Scenario

@[scenario "a minimum applies even with zero matches, but only to entities that exist"]
def emptyOrder : Scenario Unit := do
  let empty ← validate { orders := [], lines := [] }
  expect empty.oneToTwenty
  let order ← validate { orders := [1], lines := [] }
  expect order.everyLineHasAnOrder
  expect !order.oneToTwenty
  expect order.violations = ["orders: bounded requires 1 to 20 Line per Order"]

@[scenario "an order and a line can share a number, two lines cannot"]
def identity : Scenario Unit := do
  let line : Line := { id := 1, orderNumber := 1 }
  let one ← validate { orders := [1], lines := [line] }
  expect one.oneToTwenty
  let two ← validate { orders := [1], lines := [line, { line with price := 50 }] }
  expect !two.keysOnly

@[scenario "two orders with the same number fail even without relationship bounds"]
def duplicateOrders : Scenario Unit := do
  let result ← validate { orders := [1, 1], lines := [] }
  expect !result.unrestricted
  let ambiguous ← validate { orders := [1, 1], lines := [⟨1, 1, 10⟩] }
  expect ambiguous.violations = ["orders: Order.number is unique",
    "orders: bounded requires exactly 1 Order per Line"]

@[scenario "an orphan line fails even if every order has enough lines"]
def orphan : Scenario Unit := do
  let result ← validate { orders := [1], lines := [⟨1, 1, 10⟩, ⟨2, 2, 20⟩] }
  expect result.unrestricted
  expect !result.everyLineHasAnOrder
  expect !result.oneToTwenty

def linesFor (order count : Nat) : List Line :=
  (List.range count).map fun i => { id := i, orderNumber := order }

@[scenario "twenty lines fit; the twenty-first needs an order of its own"]
def upperBound : Scenario Unit := do
  let full ← validate { orders := [1], lines := linesFor 1 20 }
  expect full.oneToTwenty
  let over ← validate { orders := [1], lines := linesFor 1 21 }
  expect !over.oneToTwenty
  let splitUp ← validate { orders := [1, 2], lines := linesFor 1 20 ++ [⟨20, 2, 0⟩] }
  expect splitUp.oneToTwenty

open Reglur (Gen)

/-- Start near a boundary, then sometimes introduce an orphan or a duplicate. -/
def pickSnapshot (_ : Model) : Gen Action := do
  let orders := List.range (← Gen.below 5)
  let mut lines : List Line := []
  for order in orders do
    let count ← Gen.oneOf [0, 1, 2, 19, 20, 21]
    let offset := lines.length
    lines := lines ++ (linesFor order count).map fun line => { line with id := offset + line.id }
  let shop : Snapshot := { orders, lines }
  return .validate (match ← Gen.below 6 with
    | 0 => { shop with lines := ⟨lines.length, orders.length, 0⟩ :: lines }
    | 1 => { shop with orders := orders ++ orders.take 1 }
    | 2 => { shop with lines := lines ++ lines.take 1 }
    | _ => shop)

end ShopFixture
