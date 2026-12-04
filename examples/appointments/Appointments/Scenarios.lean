import Reglur
import Appointments.Rules

/-!
# What the booking system should do

Each scenario is one behavior: it carries out actions and says what is
expected. The build checks every expectation against the rules. The runner
then replays the same actions on the real system and checks, after every
step, that it did what the rules say.

Inside `expect`, `returned` and `announced` are what the latest action handed
back and announced, and `calendar` and `frontDesk` are what those observers
see right now.

How to read this file, top to bottom:

1. Searching
2. Booking
3. Cancelling
4. How to pick actions for random scenarios
-/

namespace Appointments

open Reglur.Scenario
open Refusal Returned Notice

/-- Half an hour, starting at the given time. -/
def halfHourAt (hour minute : Nat) : Slot := { start := time hour minute, length := 30 }

/-! ## 1. Searching -/

@[scenario "an empty day offers its three earliest openings"]
def emptyDay : Scenario Unit := do
  search (length := 30) (notBefore := opens)
  expect returned = offered [halfHourAt 9 0, halfHourAt 9 15, halfHourAt 9 30]
  expect announced = []
  expect frontDesk.nextOpening = some (time 9 0)

@[scenario "a search can start later in the day"]
def searchLater : Scenario Unit := do
  search (length := 30) (notBefore := time 13 10)
  expect returned = offered [halfHourAt 13 15, halfHourAt 13 30, halfHourAt 13 45]

/-- An hour needs the whole hour free, so the half hour at 9:30 rules out
starting at 9:00, 9:15, 9:30 and 9:45. -/
@[scenario "a search finds room for the whole length"]
def roomForTheWholeLength : Scenario Unit := do
  book (customer := "Omar") (slot := halfHourAt 9 30)
  search (length := 60) (notBefore := opens)
  expect returned = offered
    [{ start := time 10 0, length := 60 }, { start := time 10 15, length := 60 },
     { start := time 10 30, length := 60 }]

@[scenario "towards closing there is less to offer"]
def towardsClosing : Scenario Unit := do
  search (length := 60) (notBefore := time 15 45)
  expect returned = offered
    [{ start := time 15 45, length := 60 }, { start := time 16 0, length := 60 }]
  search (length := 120) (notBefore := time 15 15)
  expect returned = offered []

@[scenario "a length must be a whole number of quarter hours, and not too long"]
def lengths : Scenario Unit := do
  search (length := 20) (notBefore := opens)
  expect returned = refused invalidLength
  search (length := 0) (notBefore := opens)
  expect returned = refused invalidLength
  search (length := 135) (notBefore := opens)
  expect returned = refused invalidLength
  search (length := 120) (notBefore := opens)
  expect returned = offered
    [{ start := time 9 0, length := 120 }, { start := time 9 15, length := 120 },
     { start := time 9 30, length := 120 }]

/-! ## 2. Booking -/

@[scenario "a customer books an opening they were offered"]
def bookAnOffer : Scenario Unit := do
  search (length := 30) (notBefore := opens)
  let .offered (first :: _) ← returned | fail "expected at least one opening"
  book (customer := "Jane") (slot := first)
  expect returned = booked 1
  expect announced = [confirmationSent 1 "Jane"]
  expect calendar.bookings = [{ number := 1, customer := "Jane", slot := halfHourAt 9 0 }]
  expect frontDesk.bookings = 1
  expect frontDesk.bookedMinutes = 30
  expect frontDesk.nextOpening = some (time 9 30)

/-- An offer is not a promise. Omar books the slot Jane was offered before she
does, so her booking is refused and she has to look again. -/
@[scenario "someone else gets there first"]
def someoneElseGetsThereFirst : Scenario Unit := do
  search (length := 30) (notBefore := opens)
  let .offered (wanted :: _) ← returned | fail "expected at least one opening"
  book (customer := "Omar") (slot := wanted)
  book (customer := "Jane") (slot := wanted)
  expect returned = refused taken
  expect announced = []
  expect calendar.bookings = [{ number := 1, customer := "Omar", slot := halfHourAt 9 0 }]
  search (length := 30) (notBefore := opens)
  expect returned = offered [halfHourAt 9 30, halfHourAt 9 45, halfHourAt 10 0]

@[scenario "appointments may touch but not overlap"]
def touchingAndOverlapping : Scenario Unit := do
  book (customer := "Jane") (slot := halfHourAt 9 0)
  book (customer := "Omar") (slot := halfHourAt 9 30)
  expect returned = booked 2
  book (customer := "Ana") (slot := halfHourAt 9 15)
  expect returned = refused taken
  book (customer := "Ana") (slot := { start := time 9 45, length := 15 })
  expect returned = refused taken
  book (customer := "Ana") (slot := { start := time 10 0, length := 15 })
  expect returned = booked 3
  expect frontDesk.bookedMinutes = 75

@[scenario "a booking has to fit inside opening hours"]
def openingHours : Scenario Unit := do
  book (customer := "Jane") (slot := { start := time 8 45, length := 15 })
  expect returned = refused outsideHours
  book (customer := "Jane") (slot := { start := time 16 45, length := 30 })
  expect returned = refused outsideHours
  book (customer := "Jane") (slot := { start := time 16 45, length := 15 })
  expect returned = booked 1

/-- The reasons are tried in order: the length first, then the quarter hour. -/
@[scenario "a booking has to start on a quarter hour and last whole quarter hours"]
def quarterHours : Scenario Unit := do
  book (customer := "Jane") (slot := { start := time 9 10, length := 30 })
  expect returned = refused offTheGrid
  book (customer := "Jane") (slot := { start := time 9 0, length := 25 })
  expect returned = refused invalidLength
  book (customer := "Jane") (slot := { start := time 9 10, length := 25 })
  expect returned = refused invalidLength
  expect calendar.bookings = []

@[scenario "a full day has nothing to offer"]
def fullDay : Scenario Unit := do
  for hour in [9, 11, 13, 15] do
    book (customer := "Jane") (slot := { start := time hour 0, length := 120 })
  expect frontDesk.bookedMinutes = 480
  expect frontDesk.nextOpening = none
  search (length := 15) (notBefore := opens)
  expect returned = offered []
  book (customer := "Omar") (slot := { start := time 12 0, length := 15 })
  expect returned = refused taken

/-! ## 3. Cancelling -/

@[scenario "cancelling frees the slot, and its number is not given out again"]
def cancelling : Scenario Unit := do
  book (customer := "Jane") (slot := halfHourAt 9 0)
  book (customer := "Omar") (slot := halfHourAt 9 30)
  cancel 1
  expect returned = cancelled
  expect announced = [cancellationSent 1 "Jane"]
  expect frontDesk.nextOpening = some (time 9 0)
  cancel 1
  expect returned = refused unknownBooking
  book (customer := "Ana") (slot := halfHourAt 9 0)
  expect returned = booked 3
  expect calendar.bookings =
    [{ number := 3, customer := "Ana", slot := halfHourAt 9 0 },
     { number := 2, customer := "Omar", slot := halfHourAt 9 30 }]

/-! ## 4. Picked at random

How to choose the next action, given where the day is. The numbers are
weights: of two things, the one with twice the weight is picked twice as often. -/

open Reglur (Gen)

/-- Mostly a length that is allowed, sometimes one that is not. -/
def pickLength : Gen Nat :=
  Gen.weighted [(9, Gen.oneOf [15, 30, 30, 45, 60, 120]), (1, Gen.oneOf [0, 20, 135])]

/-- Mostly a quarter hour inside the day, sometimes off the quarter hour or
outside opening hours. -/
def pickStart : Gen Time :=
  Gen.weighted
    [ (8, do return opens + (← Gen.below 32) * quarter),
      (1, pure (time 9 10)),
      (1, Gen.oneOf [time 8 45, time 16 45, closes]) ]

/-- Mostly a booking that was made, sometimes one that never was. -/
def pickNumber (world : World) : Gen Nat := Gen.below (world.nextNumber + 1)

def pickNextAction (world : World) : Gen Action :=
  Gen.weighted
    [ (25, do return .search (length := ← pickLength) (notBefore := ← pickStart)),
      (50, do return .book (customer := ← Gen.oneOf ["Jane", "Omar", "Ana"])
                           (slot := { start := ← pickStart, length := ← pickLength })),
      (25, do return .cancel (← pickNumber world)) ]

end Appointments
