import Courses.Domain

namespace Courses.Orders

chapter "Ordering course seats" where
  description := "Add one to ten seats at a time. At four seats the group rate of €40 replaces the ordinary €50 price for every seat in the order."

@[invariant "An order holds at most twenty seats"]
def capacity (v : Summary) : Prop := v.total ≤ 20

@[transition "The number of seats ordered never decreases"]
def monotone (before after : Summary) : Prop := before.total ≤ after.total

@[transition "One request adds at most ten seats"]
def batchSize (before after : Summary) : Prop := after.total ≤ before.total + 10

@[invariant "Each seat belongs to one order of one to twenty seats"]
def assigned (r : Register) : Prop := domain_valid% r [belongsTo]

@[invariant "Order numbers and seat numbers are unique within their respective lists"]
def identified (r : Register) : Prop := domain_valid% r []

@[evidence "Valid orders have unique order and seat numbers"]
theorem identities (r : Register) (valid : assigned r) : identified r := valid.1.1

@[action "add {amount} seats"]
structure Add where
  amount : Nat

structure Request extends Add where
  before : Summary

def Request.response (r : Request) : Response :=
  let total := r.before.total + r.amount
  if r.before.submitted then
    .alreadySubmitted
  else if r.amount = 0 ∨ r.amount > 10 then
    .invalidQuantity
  else if total > 20 then
    .full
  else
    .added total (total ≥ 4)

@[rule "Refuse additions after submission and quantities outside the limits. Otherwise return the new seat count and applicable rate."]
def decision (r : Request) (effect : Reglur.Effect Summary Response) : Prop :=
  effect.returned = r.response

@[rule "Add every requested seat or leave the total unchanged"]
def total (r : Request) (effect : Reglur.Effect Summary Response) : Prop :=
  effect.after.total
    = match effect.returned with
      | .added .. => r.before.total + r.amount
      | _ => r.before.total

@[invariant "From four seats, the group rate applies to every seat in the order"]
def pricing (r : Register) : Prop :=
  ∀ s ∈ r.seats,
    s.price = if (r.seats.filter (·.orderNumber == s.orderNumber)).length ≥ 4 then 4000 else 5000

def additions := rules_for% [decision, total]

example : additions.permits ⟨⟨3⟩, ⟨2, false⟩⟩ ⟨.added 5 true, ⟨5, false⟩⟩ := by decide
example : additions.permits ⟨⟨2⟩, ⟨19, false⟩⟩ ⟨.full, ⟨19, false⟩⟩ := by decide
example : ¬ additions.permits ⟨⟨2⟩, ⟨19, false⟩⟩ ⟨.full, ⟨20, false⟩⟩ := by decide

@[lifecycle Order.status]
def checkout : Reglur.Lifecycle Status where
  initial := .draft
  terminal := [.paid]
  transitions := [(.draft, .submitted), (.submitted, .paid)]

namespace Payment
chapter "Submission and payment"

@[transition "Only a submitted order can become paid"]
def permitted (before after : Register) : Prop := domain_step% before after [checkout]

structure Request where
  before : Register
  number : Nat
  target : Status

def Request.response (r : Request) : Response :=
  match r.before.order r.number with
  | none => .missing
  | some order =>
    match order.status, r.target with
    | .paid, _ => .alreadyPaid
    | .draft, .submitted => .submitted
    | .submitted, .paid => .paid
    | .submitted, _ => .alreadySubmitted
    | .draft, _ => .notSubmitted

def Request.accepted (r : Request) : Bool := r.response == .submitted || r.response == .paid

def Request.result (r : Request) : Register :=
  if r.accepted then {
    r.before with
    orders :=
      r.before.orders.map fun o => if o.number = r.number then { o with status := r.target } else o
  }
  else
    r.before

@[rule "Accept submission and payment in order and at most once"]
def decision (r : Request) (effect : Reglur.Effect Register Response) : Prop :=
  r.target ≠ .draft → effect.returned = r.response

@[rule "Only the selected order can change status"]
def statusOnly (r : Request) (effect : Reglur.Effect Register Response) : Prop :=
  effect.after = r.result

def rules := rules_for% [decision, statusOnly]
end Payment
end Courses.Orders
