import Courses.Actions

namespace Courses
open Reglur.Scenario

namespace Goals
open Enrolment

def orderSeats : Reglur.UseCase where
  title := "Order course seats"
  actors := [administrator]
  intent := "Buy places for my team at the applicable rate."
  success := [``Orders.total, ``Orders.pricing]
  guarantees := [``Orders.capacity, ``Orders.Payment.permitted]
  requirements := [``Orders.decision, ``Orders.Payment.decision]

def inviteLearner : Reglur.UseCase where
  title := "Invite a learner"
  actors := [administrator]
  intent := "Give a team member an invitation to join the course."
  guarantees := [``repeatInvitation, ``History.kept]

def enrol : Reglur.UseCase where
  title := "Enrol in a course"
  actors := [learner]
  intent := "Use my invitation to join the course my team paid for."
  preconditions := [``eligible]
  success := [``enrolled]
  guarantees := [``refused, ``exclusive, ``retained, ``silent]
  requirements := [``reply, ``allocation]

def reminders : Reglur.UseCase where
  title := "Set a reminder"
  actors := [administrator]
  intent := "Choose how long to wait before reminding learners."

end Goals

namespace Orders

/--
The first request opens the order. The second gives the team the group rate on all five seats.
-/
@[scenario "Add twice", illustrates [Goals.orderSeats, decision, total, monotone, pricing]]
def twice : Scenario Unit := do
  expect (← add 2) = .added 2 false
  expect (← add 3) = .added 5 true
  expect (← announced) = [.added, .groupRateApplied]
  expect (← see summary).total = 5
  expect (← see orders).seats.all (·.price == 4000)

@[scenario "An addition over the limit fails in full",
  illustrates [Goals.orderSeats, capacity, total]]
def tooMany : Scenario Unit := do
  add 10
  add 9
  expect (← add 2) = .full
  expect (← see summary).total = 19
  expect (← add 1) = .added 20 true
  expect (← announced) = [.added]

@[scenario "Two administrators add seats at the same time",
  illustrates [Goals.orderSeats, assigned, monotone]]
def shared : Scenario Unit := do
  together do
    add 2
    add 3
  expect (← see summary).total = 5
  submit 1

end Orders

namespace Enrolment

/--
Jo cannot join until payment is confirmed. After enrolment the invitation cannot claim another seat.
-/
@[scenario]
def enrol : Scenario.Example where
  title := "Invite a learner after payment"
  illustrates := [
    ``Goals.inviteLearner, ``Goals.enrol, ``Orders.Payment.permitted,
    ``eligible, ``enrolled, ``refused, ``exclusive
  ]
  steps := do
    add 2
    expect (← submit 1) = .submitted
    expect (← add 1) = .alreadySubmitted
    expect (← invite "Jo") = .paymentRequired
    paymentReceived 1
    expect (← invite "Jo") = .invited 1
    expect (← claim (seat := 1) (code := 1)) = .enrolled 1
    expect (← claim (seat := 2) (code := 1)) = .alreadyEnrolled

@[scenario "A repeated payment confirmation sends no second notice",
  illustrates [Goals.orderSeats, Orders.Payment.decision, Orders.Payment.statusOnly]]
def duplicate : Scenario Unit := do
  add 1
  expect (← paymentReceived 1) = .notSubmitted
  submit 1
  paymentReceived 1
  expect (← announced) = [.paymentConfirmed]
  expect (← paymentReceived 1) = .alreadyPaid
  expect (← announced) = []

@[scenario "Invite two learners for the last seat",
  illustrates [Goals.inviteLearner, Goals.enrol, History.kept, exclusive, retained]]
def lastSeat : Scenario Unit := do
  paidOrder
  together do
    invite "Jo"
    invite "Al"
  expect (← see invitations).codes = [1, 2]
  together do
    claim (seat := 1) (code := 1)
    claim (seat := 1) (code := 2)
  let seats := (← see orders).seats
  expect seats.map (·.allocation) = [.claimed]
  expect (← claim (seat := 1) (code := 1)) ∈ [Response.alreadyEnrolled, .seatTaken]

@[scenario "Two administrators change the reminder delay", illustrates [Goals.reminders]]
def concurrentEdits : Scenario Unit := do
  quickly (together do
    setReminder 4
    setReminder 7)
  let days := (← see invitations).reminderDays
  expect days = 4 ∨ days = 7
  expect (← checkReminder) = .reminder days
  expect (← checkReminder) = .reminder days

@[scenario "Invite the same learner again", illustrates [Goals.inviteLearner, repeatInvitation]]
def repeatInvite : Scenario Unit := do
  paidOrder
  let first ← invite "Jo"
  expect (← invite "Jo") = first
  expect (← announced) = []
  expect (← see invitations).codes = [1]
  claim (seat := 1) (code := 1)

end Enrolment

namespace Orders

@[scenario "Two valid requests can fill the order together",
  illustrates [Goals.orderSeats, capacity, assigned, pricing]]
def twoBatches : Scenario Unit := do
  together do
    add 10
    add 10
  expect (← see summary).total = 20
  expect (← add 1) = .full

@[scenario "A refused quantity leaves the order empty",
  illustrates [Goals.orderSeats, decision, total]]
def invalidQuantity : Scenario Unit := do
  expect (← add 0) = .invalidQuantity
  expect (← add 11) = .invalidQuantity
  expect (← submit 1) = .missing
  expect (← see orders).orders = []

end Orders

namespace Enrolment

@[scenario "Claim the same seat again", illustrates [Goals.enrol, reply, allocation, silent]]
def ownSeat : Scenario Unit := do
  paidOrder
  expect (← invite "Jo") = .invited 1
  expect (← claim 1 1) = .enrolled 1
  expect (← claim 1 1) = .alreadyEnrolled
  expect (← announced) = []

end Enrolment
end Courses
