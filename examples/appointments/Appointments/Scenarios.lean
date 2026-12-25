import Reglur
import Appointments.Rules

/-!
# What the booking system should do

Each scenario is one behavior: it carries out actions and says what is
expected. The build checks every expectation against the rules. The runner
then replays the same actions on the real system and checks, after every
step, that it did what the rules say.

A step can be asked what its action handed back, as in
`let result ← book ...`. `(← announced)` is what the latest action
announced, and `(← see calendar)` is what that observer sees right now.

A booking's number is the system's to choose, so a scenario that needs one
later takes it from the booking: `let .booked janes ← book ...`. Where a
number is written out, as in `booked 1`, it says which booking of the scenario
it is: the first.

Every scenario starts at eight in the morning on day 0, an hour before
opening, with nothing booked.

How to read this file, top to bottom:

1. Searching
2. Booking
3. Cancelling
4. Who may cancel
5. Time passing
6. Reminders
7. At the same moment
8. How to pick actions for random scenarios
-/

namespace Appointments

open Reglur.Scenario
open Refusal Returned Notice

/-- The day every scenario starts on. -/
def today : Nat := 0

/-- Half an hour today, starting at the given time. -/
def halfHourAt (hour minute : Nat) : Slot := {
  day := today
  start := time hour minute
  duration := 30
}

/-- An hour today, starting at the given time. -/
def hourAt (hour minute : Nat) : Slot := { day := today, start := time hour minute, duration := 60 }

/-- The same slot a day later. -/
def tomorrow (slot : Slot) : Slot := { slot with day := slot.day + 1 }

/-! ## 1. Searching -/

@[scenario "an empty day offers its three earliest openings"]
def emptyDay : Scenario Unit := do
  let result ← search (day := today) (duration := 30) (notBefore := opens)
  expect result = offered [halfHourAt 9 0, halfHourAt 9 15, halfHourAt 9 30]
  expect (← announced) = []
  expect (← see frontDesk).nextOpening = some (time 9 0)

@[scenario "a search can start later in the day"]
def searchLater : Scenario Unit := do
  let result ← search (day := today) (duration := 30) (notBefore := time 13 10)
  expect result = offered [halfHourAt 13 15, halfHourAt 13 30, halfHourAt 13 45]

@[scenario "a search can look at another day"]
def searchAnotherDay : Scenario Unit := do
  book (as := "Omar") (slot := halfHourAt 9 0)
  let result ← search (day := today + 1) (duration := 30) (notBefore := opens)
  expect result
    = offered [tomorrow (halfHourAt 9 0), tomorrow (halfHourAt 9 15), tomorrow (halfHourAt 9 30)]

/--
An hour needs the whole hour free, so the half hour at 9:30 rules out
starting at 9:00, 9:15, 9:30 and 9:45.
-/
@[scenario "a search finds room for the full requested duration"]
def roomForTheFullDuration : Scenario Unit := do
  book (as := "Omar") (slot := halfHourAt 9 30)
  let result ← search (day := today) (duration := 60) (notBefore := opens)
  expect result = offered [hourAt 10 0, hourAt 10 15, hourAt 10 30]

@[scenario "towards closing there is less to offer"]
def towardsClosing : Scenario Unit := do
  let result ← search (day := today) (duration := 60) (notBefore := time 15 45)
  expect result = offered [hourAt 15 45, hourAt 16 0]
  let result ← search (day := today) (duration := 120) (notBefore := time 15 15)
  expect result = offered []

@[scenario "the duration must be a multiple of 15 minutes, from 15 to 120 minutes"]
def durations : Scenario Unit := do
  let result ← search (day := today) (duration := 20) (notBefore := opens)
  expect result = refused invalidDuration
  let result ← search (day := today) (duration := 0) (notBefore := opens)
  expect result = refused invalidDuration
  let result ← search (day := today) (duration := 135) (notBefore := opens)
  expect result = refused invalidDuration
  let result ← search (day := today) (duration := 120) (notBefore := opens)
  expect result
    = offered [
      { day := today, start := time 9 0, duration := 120 },
      { day := today, start := time 9 15, duration := 120 },
      { day := today, start := time 9 30, duration := 120 }
    ]

/-! ## 2. Booking -/

@[scenario "a customer books an opening they were offered"]
def bookAnOffer : Scenario Unit := do
  let .offered (first :: _) ← search (day := today) (duration := 30) (notBefore := opens)
    | fail "expected at least one opening"
  let result ← book (as := "Jane") (slot := first)
  expect result = booked 1
  expect (← announced) = [confirmationSent 1 "Jane"]
  expect (← see calendar).bookings = [{ number := 1, customer := "Jane", slot := halfHourAt 9 0 }]
  expect (← see frontDesk).bookings = 1
  expect (← see frontDesk).bookedMinutes = 30
  expect (← see frontDesk).nextOpening = some (time 9 30)

/--
An offer is not a promise. Omar books the slot Jane was offered before she
does, so her booking is refused and she has to look again.
-/
@[scenario "someone else gets there first"]
def someoneElseGetsThereFirst : Scenario Unit := do
  let .offered (wanted :: _) ← search (day := today) (duration := 30) (notBefore := opens)
    | fail "expected at least one opening"
  book (as := "Omar") (slot := wanted)
  let result ← book (as := "Jane") (slot := wanted)
  expect result = refused taken
  expect (← announced) = []
  expect (← see calendar).bookings = [{ number := 1, customer := "Omar", slot := halfHourAt 9 0 }]
  let result ← search (day := today) (duration := 30) (notBefore := opens)
  expect result = offered [halfHourAt 9 30, halfHourAt 9 45, halfHourAt 10 0]

@[scenario "appointments may touch but not overlap"]
def touchingAndOverlapping : Scenario Unit := do
  book (as := "Jane") (slot := halfHourAt 9 0)
  let result ← book (as := "Omar") (slot := halfHourAt 9 30)
  expect result = booked 2
  let result ← book (as := "Ana") (slot := halfHourAt 9 15)
  expect result = refused taken
  let result ← book (as := "Ana") (slot := { day := today, start := time 9 45, duration := 15 })
  expect result = refused taken
  let result ← book (as := "Ana") (slot := { day := today, start := time 10 0, duration := 15 })
  expect result = booked 3
  expect (← see frontDesk).bookedMinutes = 75

@[scenario "the same time on another day is a different slot"]
def anotherDay : Scenario Unit := do
  book (as := "Jane") (slot := halfHourAt 9 0)
  let result ← book (as := "Omar") (slot := tomorrow (halfHourAt 9 0))
  expect result = booked 2
  expect (← see calendar).bookings
    = [
      { number := 1, customer := "Jane", slot := halfHourAt 9 0 },
      { number := 2, customer := "Omar", slot := tomorrow (halfHourAt 9 0) }
    ]

@[scenario "a booking has to fit inside opening hours"]
def openingHours : Scenario Unit := do
  let result ← book (as := "Jane") (slot := { day := today, start := time 8 45, duration := 15 })
  expect result = refused outsideHours
  let result ← book (as := "Jane") (slot := { day := today, start := time 16 45, duration := 30 })
  expect result = refused outsideHours
  let result ← book (as := "Jane") (slot := { day := today, start := time 16 45, duration := 15 })
  expect result = booked 1

/-- Check the duration before checking whether the start time falls on a quarter hour. -/
@[scenario "a booking has to start on a quarter hour and last whole quarter hours"]
def quarterHours : Scenario Unit := do
  let result ← book (as := "Jane") (slot := { day := today, start := time 9 10, duration := 30 })
  expect result = refused offTheGrid
  let result ← book (as := "Jane") (slot := { day := today, start := time 9 0, duration := 25 })
  expect result = refused invalidDuration
  let result ← book (as := "Jane") (slot := { day := today, start := time 9 10, duration := 25 })
  expect result = refused invalidDuration
  expect (← see calendar).bookings = []

@[scenario "a full day has nothing to offer"]
def fullDay : Scenario Unit := do
  for hour in [9, 11, 13, 15] do
    book (as := "Jane") (slot := { day := today, start := time hour 0, duration := 120 })
  expect (← see frontDesk).bookedMinutes = 480
  expect (← see frontDesk).nextOpening = none
  let result ← search (day := today) (duration := 15) (notBefore := opens)
  expect result = offered []
  let result ← book (as := "Omar") (slot := { day := today, start := time 12 0, duration := 15 })
  expect result = refused taken

/-! ## 3. Cancelling -/

@[scenario "cancelling frees the slot, and its number is not given out again"]
def cancelling : Scenario Unit := do
  let .booked janes ← book (as := "Jane") (slot := halfHourAt 9 0)
    | fail "not booked"
  let .booked omars ← book (as := "Omar") (slot := halfHourAt 9 30)
    | fail "not booked"
  let result ← cancel (as := "Jane") (number := janes)
  expect result = cancelled
  expect (← announced) = [cancellationSent janes "Jane"]
  expect (← see frontDesk).nextOpening = some (time 9 0)
  let result ← cancel (as := "Jane") (number := janes)
  expect result = refused unknownBooking
  let result ← book (as := "Ana") (slot := halfHourAt 9 0)
  expect result = booked 3
  expect (← see calendar).bookings
    = [
      { number := 3, customer := "Ana", slot := halfHourAt 9 0 },
      { number := omars, customer := "Omar", slot := halfHourAt 9 30 }
    ]

/-! ## 4. Who may cancel -/

@[scenario "only the customer who made a booking can cancel it"]
def notYourBooking : Scenario Unit := do
  let .booked janes ← book (as := "Jane") (slot := halfHourAt 9 0)
    | fail "not booked"
  let result ← cancel (as := "Omar") (number := janes)
  expect result = refused notYours
  expect (← announced) = []
  expect (← see calendar).bookings
    = [{ number := janes, customer := "Jane", slot := halfHourAt 9 0 }]
  let result ← cancel (as := "Jane") (number := janes)
  expect result = cancelled

/--
"Not yours" is only said about a booking that exists. A number that was
never given out is unknown, whoever asks.
-/
@[scenario "a booking that never was is unknown to everyone"]
def neverWas : Scenario Unit := do
  book (as := "Jane") (slot := halfHourAt 9 0)
  let result ← cancel (as := "Omar") (number := 2)
  expect result = refused unknownBooking

/-! ## 5. Time passing -/

@[scenario "the clock starts at eight on day 0 and moves when time passes"]
def theClock : Scenario Unit := do
  expect (← see frontDesk).day = 0
  expect (← see frontDesk).time = time 8 0
  let result ← wait (minutes := 90)
  expect result = waited
  expect (← announced) = []
  expect (← see frontDesk).time = time 9 30
  wait (minutes := hours 24)
  expect (← see frontDesk).day = 1
  expect (← see frontDesk).time = time 9 30

/--
At 9:10 the quarter hour that started at 9:00 is gone, and the one at 9:15
is still to come.
-/
@[scenario "what has already started cannot be booked"]
def alreadyGone : Scenario Unit := do
  wait (minutes := 70)
  let result ← book (as := "Jane") (slot := halfHourAt 9 0)
  expect result = refused inThePast
  let result ← search (day := today) (duration := 30) (notBefore := opens)
  expect result = offered [halfHourAt 9 15, halfHourAt 9 30, halfHourAt 9 45]
  expect (← see frontDesk).nextOpening = some (time 9 15)
  let result ← book (as := "Jane") (slot := halfHourAt 9 15)
  expect result = booked 1

@[scenario "a slot can be booked at the very moment it starts"]
def onTheDot : Scenario Unit := do
  wait (minutes := 60)
  let result ← book (as := "Jane") (slot := halfHourAt 9 0)
  expect result = booked 1

@[scenario "yesterday has nothing to offer"]
def yesterday : Scenario Unit := do
  wait (minutes := days 1)
  let result ← search (day := today) (duration := 30) (notBefore := opens)
  expect result = offered []
  let result ← book (as := "Jane") (slot := halfHourAt 16 0)
  expect result = refused inThePast
  expect (← see frontDesk).nextOpening = some (time 9 0)

@[scenario "an appointment cannot be cancelled once it has started"]
def tooLateToCancel : Scenario Unit := do
  let .booked first ← book (as := "Jane") (slot := halfHourAt 9 0)
    | fail "not booked"
  wait (minutes := 59)
  let result ← cancel (as := "Jane") (number := first)
  expect result = cancelled
  let .booked second ← book (as := "Jane") (slot := halfHourAt 9 0)
    | fail "not booked"
  wait (minutes := 1)
  let result ← cancel (as := "Jane") (number := second)
  expect result = refused alreadyStarted
  expect (← see calendar).bookings
    = [{ number := second, customer := "Jane", slot := halfHourAt 9 0 }]

/-! ## 6. Reminders -/

/--
Booked at eight for nine the next morning. The reminder is due at nine
this morning: not a minute before, and only once.
-/
@[scenario "a reminder goes out a day before the appointment"]
def reminder : Scenario Unit := do
  let .booked janes ← book (as := "Jane") (slot := tomorrow (halfHourAt 9 0))
    | fail "not booked"
  wait (minutes := 59)
  expect (← announced) = []
  wait (minutes := 1)
  expect (← announced) = [reminderSent janes "Jane"]
  wait (minutes := hours 24)
  expect (← announced) = []

/--
At ten, the reminder for nine tomorrow should already have gone. It is not
sent late.
-/
@[scenario "a booking made less than a day ahead gets no reminder"]
def tooLateForAReminder : Scenario Unit := do
  wait (minutes := hours 2)
  book (as := "Jane") (slot := tomorrow (halfHourAt 9 0))
  wait (minutes := hours 24)
  expect (← announced) = []

@[scenario "a cancelled booking gets no reminder"]
def noReminderAfterCancelling : Scenario Unit := do
  let .booked janes ← book (as := "Jane") (slot := tomorrow (halfHourAt 9 0))
    | fail "not booked"
  cancel (as := "Jane") (number := janes)
  wait (minutes := hours 24)
  expect (← announced) = []

@[scenario "reminders that fall due together go out earliest appointment first"]
def severalReminders : Scenario Unit := do
  let .booked omars ← book (as := "Omar") (slot := tomorrow (halfHourAt 11 0))
    | fail "not booked"
  let .booked janes ← book (as := "Jane") (slot := tomorrow (halfHourAt 9 0))
    | fail "not booked"
  let .booked anas ← book (as := "Ana") (slot := tomorrow (tomorrow (halfHourAt 9 0)))
    | fail "not booked"
  wait (minutes := hours 4)
  expect (← announced) = [reminderSent janes "Jane", reminderSent omars "Omar"]
  expect participants.notifications (← announced)
    = [
      ⟨⟨"Customer", some "Jane"⟩, "Reminder for booking 2"⟩,
      ⟨⟨"Customer", some "Omar"⟩, "Reminder for booking 1"⟩
    ]
  wait (minutes := hours 24)
  expect (← announced) = [reminderSent anas "Ana"]

/-!
## 7. At the same moment

The steps inside `together` reach the system at the same moment. The rules do
not say who comes first. What is expected afterwards has to hold either way,
and the system has to end up as if one of them had.
-/

/--
One of them gets the slot and the other is refused. Never both, and never
neither.
-/
@[scenario "two customers want the same slot at the same moment"]
def sameSlotAtOnce : Scenario Unit := do
  together do
    book (as := "Jane") (slot := halfHourAt 9 0)
    book (as := "Omar") (slot := halfHourAt 9 0)
  expect (← see calendar).bookings.length = 1
  expect (← see frontDesk).bookedMinutes = 30
  let result ← book (as := "Ana") (slot := halfHourAt 9 0)
  expect result = refused taken

@[scenario "twenty customers want the same slot at the same moment"]
def twentyAtOnce : Scenario Unit := do
  together do
    for place in List.range 20 do
      book (as := s!"customer {place + 1}") (slot := halfHourAt 9 0)
  expect (← see calendar).bookings.length = 1
  expect (← see frontDesk).bookedMinutes = 30

@[scenario "three customers want overlapping slots at the same moment"]
def overlappingAtOnce : Scenario Unit := do
  together do
    book (as := "Jane") (slot := hourAt 9 0)
    book (as := "Omar") (slot := hourAt 9 30)
    book (as := "Ana") (slot := hourAt 10 0)
  -- Either Omar alone got in, or Jane and Ana did.
  expect (← see frontDesk).bookedMinutes = 60 ∨ (← see frontDesk).bookedMinutes = 120

@[scenario "customers who want different slots at the same moment all get them"]
def differentSlotsAtOnce : Scenario Unit := do
  together do
    book (as := "Jane") (slot := halfHourAt 9 0)
    book (as := "Omar") (slot := halfHourAt 9 30)
    book (as := "Ana") (slot := halfHourAt 10 0)
  expect (← see frontDesk).bookings = 3
  expect (← see frontDesk).nextOpening = some (time 10 30)

/--
Omar gets the slot if Jane's cancellation came first, and is refused if
his booking did. Either way one customer holds it, or none: never two.
-/
@[scenario "a slot is cancelled and booked at the same moment"]
def cancelledAndBookedAtOnce : Scenario Unit := do
  let .booked janes ← book (as := "Jane") (slot := halfHourAt 9 0)
    | fail "not booked"
  together do
    cancel (as := "Jane") (number := janes)
    book (as := "Omar") (slot := halfHourAt 9 0)
  expect (← see calendar).bookings.length ≤ 1
  expect (← see calendar).bookings.all fun booking => booking.customer = "Omar"

/-!
## 8. Picked at random

How to choose the next action, given where things stand. The numbers are
weights: of two things, the one with twice the weight is picked twice as often.
-/

open Reglur (Gen)

def pickCustomer : Gen Customer := Gen.oneOf ["Jane", "Omar", "Ana"]

/-- Mostly a duration that is allowed, sometimes one that is not. -/
def pickDuration : Gen Nat :=
  Gen.weighted [(9, Gen.oneOf [15, 30, 30, 45, 60, 120]), (1, Gen.oneOf [0, 20, 135])]

/--
Mostly a quarter hour inside the day, sometimes off the quarter hour or
outside opening hours.
-/
def pickStart : Gen Time :=
  Gen.weighted [
    (8, do return opens + (← Gen.below 32) * quarter),
    (1, pure (time 9 10)),
    (1, Gen.oneOf [time 8 45, time 16 45, closes])
  ]

/-- Mostly today or one of the next two days, sometimes the day before. -/
def pickDay (model : Model) : Gen Nat :=
  Gen.weighted [(9, do return model.today + (← Gen.below 3)), (1, pure (model.today - 1))]

/-- Mostly a booking that was made, sometimes one that never was. -/
def pickNumber (model : Model) : Gen Nat := Gen.below (model.nextNumber + 1)

/-- Mostly the customer whose booking it is, sometimes someone else. -/
def pickCancel (model : Model) : Gen Action := do
  let number ← pickNumber model
  let customer ←
    match model.find ⟨number⟩ with
    | some booking => Gen.weighted [(4, pure booking.customer), (1, pickCustomer)]
    | none => pickCustomer
  return .cancel (as := customer) (number := ⟨number⟩)

/-- From a few minutes to a whole day. -/
def pickWait : Gen Nat := Gen.oneOf [5, 20, 60, hours 3, hours 8, hours 24]

def pickNextAction (model : Model) : Gen Action :=
  Gen.weighted [
    (
      20,
      do
        return .search (day := ← pickDay model) (duration := ← pickDuration)
          (notBefore := ← pickStart)
    ),
    (
      45,
      do
        return .book (as := ← pickCustomer)
          (slot := { day := ← pickDay model, start := ← pickStart, duration := ← pickDuration })
    ),
    (20, pickCancel model),
    (15, do return .wait (minutes := ← pickWait))
  ]

end Appointments
