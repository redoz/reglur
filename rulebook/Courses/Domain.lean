import Reglur

namespace Courses

@[value]
inductive Status where
  | draft
  | submitted
  | paid
deriving Repr, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- A team places one order for an online course. Submitting the order fixes the number of seats. -/
@[entity number]
structure Order where
  number : Nat
  status : Status := .draft
deriving Repr, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

abbrev Invitation := Reglur.Handle "invitation"
abbrev Learner := Reglur.OwnName "learner"

@[value]
inductive Allocation where
  | available
  | claimed
deriving Repr, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- A seat gives one learner access to the course. Its price is in euro cents. -/
@[entity number]
structure Seat where
  number : Nat
  orderNumber : Nat
  price : Nat := 5000
  allocation : Allocation := .available
  invitation : Option Invitation := none
deriving Repr, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- Each seat belongs to one order. A team can buy one to twenty seats. -/
@[relationship (per seat := .exactly 1) (per order := .between 1 20)]
def belongsTo (seat : Seat) (order : Order) : Prop := seat.orderNumber = order.number

instance (s : Seat) (o : Order) : Decidable (belongsTo s o) :=
  inferInstanceAs (Decidable (s.orderNumber = o.number))

@[domain]
structure Register where
  orders : List Order := []
  seats : List Seat := []
deriving Repr, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

def Register.order (r : Register) (number : Nat) := r.orders.find? fun o => o.number == number

structure Summary where
  total : Nat
  submitted : Bool
deriving Lean.ToJson, Lean.FromJson

/-- The team can see the invitation codes in issue order and the delay before a reminder. -/
structure Invitations where
  codes : List Invitation := []
  reminderDays : Nat := 3
deriving DecidableEq, Lean.ToJson, Lean.FromJson

structure Model where
  register : Register := {}
  invitations : Invitations := {}
  learners : List Learner := []
deriving DecidableEq

inductive Response where
  | added (total : Nat) (groupRate : Bool)
  | invalidQuantity
  | full
  | missing
  | alreadySubmitted
  | alreadyPaid
  | notSubmitted
  | submitted
  | paid
  | paymentRequired
  | invalidInvitation
  | alreadyEnrolled
  | seatTaken
  | invited (code : Invitation)
  | enrolled (seat : Nat)
  | reminder (days : Nat)
deriving Repr, DecidableEq, Lean.ToJson, Lean.FromJson

inductive Notice where
  | added
  | groupRateApplied
  | paymentConfirmed
  | invited (code : Invitation)
  | reminderChanged (days : Nat)
deriving Repr, DecidableEq, Lean.ToJson

abbrev Outcome := Reglur.Outcome Model Response Notice

@[observer]
def summary : Reglur.Observer Model Summary where
  name := "order summary"
  sees m := ⟨m.register.seats.length, m.register.orders.any (·.status != .draft)⟩

@[observer]
def orders : Reglur.Observer Model Register where
  name := "orders"
  sees := Model.register

@[observer]
def invitations : Reglur.Observer Model Invitations where
  name := "invitation history"
  slow := true
  sees := Model.invitations

end Courses
