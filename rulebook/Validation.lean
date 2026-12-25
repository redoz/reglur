import Validation.Verdicts

/-!
Test Reglur's snapshot validator against an independent count of matches.
Use the course entities, but never ask the validator for the expected answer.
-/
namespace Validation

open Courses (Register Seat Order)

structure Model where
deriving DecidableEq

def expected (r : Register) : Verdicts :=
  let numbers := r.orders.map Order.number
  let ordersUnique := decide numbers.Nodup
  let seatsUnique := decide (r.seats.map Seat.number).Nodup
  let distinct := ordersUnique && seatsUnique
  let owned := r.seats.all fun seat => numbers.count seat.orderNumber == 1
  let inRange :=
    numbers.all fun number =>
      let count := r.seats.countP (·.orderNumber == number)
      1 ≤ count && count ≤ 20
  let valid := distinct && owned && inRange
  let violations :=
    [
      (ordersUnique, "orders: Order.number is unique"),
      (seatsUnique, "orders: Seat.number is unique"),
      (owned, "orders: belongsTo requires exactly 1 Order per Seat"),
      (inRange, "orders: belongsTo requires 1 to 20 Seat per Order")
    ].filterMap fun (kept, title) => if kept then none else some title
  {
    keysOnly := distinct
    unrestricted := distinct
    everySeatHasAnOrder := distinct && owned
    oneToTwenty := valid
    ordersReversed := valid
    seatsReversed := valid
    pricesChanged := valid
    violations
  }

@[action "validate {register}"]
def Model.validate (model : Model) (register : Register)
    : Reglur.Outcome Model Verdicts Reglur.Silent := {
  model
  returned := expected register
  announced := []
}

declare_actions
open Reglur.Scenario

private def order (number : Nat) : Order := { number }
private def seat (number orderNumber : Nat) : Seat := { number, orderNumber }

@[scenario "Only an existing order needs at least one seat"]
def emptyOrder : Scenario Unit := do
  expect (← validate {}).oneToTwenty
  let result ← validate { orders := [order 1] }
  expect result.everySeatHasAnOrder
  expect !result.oneToTwenty
  expect result.violations = ["orders: belongsTo requires 1 to 20 Seat per Order"]

@[scenario "An order and a seat can share a number, two seats cannot"]
def identity : Scenario Unit := do
  let first := seat 1 1
  expect (← validate ⟨[order 1], [first]⟩).oneToTwenty
  let two ← validate ⟨[order 1], [first, { first with price := 4000 }]⟩
  expect !two.keysOnly

@[scenario "Two orders with the same number fail even without relationship bounds"]
def duplicateOrders : Scenario Unit := do
  let orders := [order 1, order 1]
  expect !(← validate { orders }).unrestricted
  let ambiguous ← validate ⟨orders, [seat 1 1]⟩
  expect ambiguous.violations
    = [
      "orders: Order.number is unique",
      "orders: belongsTo requires exactly 1 Order per Seat"
    ]

@[scenario "A seat without an order fails even if every order has enough seats"]
def orphan : Scenario Unit := do
  let result ← validate ⟨[order 1], [seat 1 1, seat 2 2]⟩
  expect result.unrestricted
  expect !result.everySeatHasAnOrder
  expect !result.oneToTwenty

def seatsFor (number count : Nat) (offset := 0) : List Seat :=
  (List.range count).map fun i => seat (offset + i + 1) number

@[scenario "Twenty seats fit; the twenty-first needs a separate order"]
def upperBound : Scenario Unit := do
  expect (← validate ⟨[order 1], seatsFor 1 20⟩).oneToTwenty
  expect !(← validate ⟨[order 1], seatsFor 1 21⟩).oneToTwenty
  expect (← validate ⟨[order 1, order 2], seatsFor 1 20 ++ [seat 21 2]⟩).oneToTwenty

open Reglur (Gen)

def pickSnapshot (_ : Model) : Gen Action := do
  let orders := (List.range (← Gen.below 5)).map order
  let mut seats := []
  for o in orders do
    let count ← Gen.oneOf [0, 1, 2, 19, 20, 21]
    seats := seats ++ seatsFor o.number count seats.length
  let r : Register := { orders, seats }
  return .validate (match ← Gen.below 6 with
    | 0 => { r with seats := seat (seats.length + 1) orders.length :: seats }
    | 1 => { r with orders := orders ++ orders.take 1 }
    | 2 => { r with seats := seats ++ seats.take 1 }
    | _ => r)

def law (title : String) (holds : Register → Verdicts → Bool) : Reglur.Law :=
  Reglur.Law.ofCheck title fun seen => do
    let some action := seen.action
      | return none
    let register ← (← action.getObjVal? "validate").getObjValAs? Register "register"
    return some (holds register (← Lean.fromJson? seen.returned))

def validationLaws : List Reglur.Law := [
  law "the derived laws agree with snapshot validity" fun _ answer =>
    answer.violations.isEmpty == answer.oneToTwenty,
  law "a repeated identity invalidates the snapshot" fun r answer =>
    !answer.keysOnly || ((r.orders.map Order.number).Nodup && (r.seats.map Seat.number).Nodup),
  law "unrestricted relationships impose no extra conditions" fun _ answer =>
    answer.unrestricted == answer.keysOnly,
  law "adding relationship bounds cannot repair an invalid snapshot" fun _ answer =>
    (!answer.oneToTwenty || answer.everySeatHasAnOrder)
      && (!answer.everySeatHasAnOrder || answer.keysOnly),
  law "reversing either collection preserves validity" fun _ answer =>
    answer.ordersReversed == answer.oneToTwenty && answer.seatsReversed == answer.oneToTwenty,
  law "changing prices cannot affect a relationship based on order numbers" fun _ answer =>
    answer.pricesChanged == answer.oneToTwenty,
  law "every accepted seat names an existing order when ownership is required" fun r answer =>
    !answer.everySeatHasAnOrder || r.seats.all fun s => r.orders.any (·.number == s.orderNumber),
  law "even an order with no matching seats is subject to the minimum" fun r answer =>
    !answer.oneToTwenty || r.orders.all fun o => r.seats.any (·.orderNumber == o.number),
  law "no order may have more than twenty seats under the tighter bounds" fun r answer =>
    !answer.oneToTwenty || r.orders.all fun o => r.seats.countP (·.orderNumber == o.number) ≤ 20
]

declare_rulebook "Course register validation" where
  laws := validationLaws
  pickAction := pickSnapshot
  randomScenarios := 150
  shortest := 1
  longest := 2

#eval rulebook.check
end Validation

def main (args : List String) : IO UInt32 := Validation.rulebook.main args
