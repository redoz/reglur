import Reglur

/-!
# Booking appointments

One practitioner, one day. A customer searches for openings of a given
length, picks one of those offered, and books it. Between the search and the
booking someone else may have taken it.

How to read this file, top to bottom:

1. The day
2. The world: what the system remembers
3. What an action hands back and announces
4. The actions
5. Who can see what

What the system should do in particular situations is in `Scenarios.lean`.
The things that must always be true are in `Laws.lean`.

Not described here:

* More than one day, or more than one practitioner.
* Two customers booking at the very same moment. Every action here happens on
  its own.
-/

namespace Appointments

/-! ## 1. The day -/

/-- A time of day, in minutes since midnight. -/
abbrev Time := Nat

/-- `time 9 30` is half past nine. -/
def time (hour minute : Nat) : Time := hour * 60 + minute

def opens : Time := time 9 0
def closes : Time := time 17 0

/-- Appointments start on the quarter hour, and last a whole number of quarter
hours. -/
def quarter : Nat := 15

/-- The longest appointment, in minutes. -/
def longest : Nat := 120

/-- How many openings a search offers at most. -/
def offers : Nat := 3

def validLength (length : Nat) : Bool :=
  length > 0 && length % quarter == 0 && length ≤ longest

/-- A stretch of the day: when it starts and how many minutes it lasts. -/
structure Slot where
  start  : Time
  length : Nat
deriving Repr, DecidableEq, Inhabited

namespace Slot

def finish (slot : Slot) : Time := slot.start + slot.length

/-- Two slots overlap when each starts before the other has finished. Slots
that only touch, one ending as the other starts, do not. -/
def overlaps (one other : Slot) : Bool :=
  one.start < other.finish && other.start < one.finish

end Slot

/-- Every time an appointment could start: each quarter hour from opening. -/
def startTimes : List Time :=
  (List.range ((closes - opens) / quarter)).map fun step => opens + step * quarter

/-! ## 2. The world: what the system remembers -/

structure Booking where
  number   : Nat      -- the booking's number, given out in order: 1, 2, 3, ...
  customer : String
  slot     : Slot
deriving Repr, DecidableEq

/-- The value after each `:=` is what a new day has: no bookings. Every scenario
starts from that world. -/
structure World where
  bookings   : List Booking := []   -- in the order they were made
  nextNumber : Nat := 1             -- the number the next booking will get
deriving Repr, DecidableEq

/-! ## 3. What an action hands back and announces -/

inductive Refusal where
  | invalidLength    -- not a whole number of quarter hours, or too long
  | offTheGrid       -- does not start on a quarter hour
  | outsideHours     -- starts before opening or ends after closing
  | taken            -- overlaps a booking that is already there
  | unknownBooking
deriving Repr, DecidableEq

inductive Returned where
  | offered (slots : List Slot)   -- the openings found, earliest first
  | booked (number : Nat)         -- the new booking's number
  | cancelled
  | refused (reason : Refusal)
deriving Repr, DecidableEq

/-- What the system sends out to a customer. -/
inductive Notice where
  | confirmationSent (number : Nat) (customer : String)
  | cancellationSent (number : Nat) (customer : String)
deriving Repr, DecidableEq

/-- What an action hands back, what it announces, and the world it leaves. -/
abbrev Outcome := Reglur.Outcome World Returned Notice

/-- A refusal changes nothing and announces nothing. -/
def refuse (world : World) (reason : Refusal) : Outcome :=
  { returned := .refused reason, announced := [], world := world }

namespace World

/-- Whether nothing that is booked overlaps the slot. -/
def free (world : World) (slot : Slot) : Bool :=
  world.bookings.all fun booking => !booking.slot.overlaps slot

def find (world : World) (number : Nat) : Option Booking :=
  world.bookings.find? fun booking => booking.number == number

/-- Why a slot cannot be booked, if it cannot. The reasons are tried in this
order, and the first that applies is the one given. -/
def problemWith (world : World) (slot : Slot) : Option Refusal :=
  if !validLength slot.length then some .invalidLength
  else if slot.start % quarter != 0 then some .offTheGrid
  else if slot.start < opens || slot.finish > closes then some .outsideHours
  else if !world.free slot then some .taken
  else none

/-- Every slot of the given length that could be booked right now and does not
start before `notBefore`, earliest first. -/
def openings (world : World) (length : Nat) (notBefore : Time) : List Slot :=
  (startTimes.map fun start => ({ start := start, length := length } : Slot)).filter fun slot =>
    slot.start ≥ notBefore && (world.problemWith slot).isNone

end World

/-! ## 4. The actions -/

/-- Look for openings. The earliest few are offered. Looking changes nothing,
so an offer is not a promise: someone else may book the slot first. -/
@[action "search for {length} minutes, not before {notBefore}"]
def World.search (world : World) (length : Nat) (notBefore : Time) : Outcome :=
  if !validLength length then refuse world .invalidLength
  else
    { returned := .offered ((world.openings length notBefore).take offers),
      announced := [], world := world }

/-- Book a slot. It need not be one that was offered: any slot that is still
free, inside opening hours and on the quarter hour will do. -/
@[action "book {slot} for {customer}"]
def World.book (world : World) (customer : String) (slot : Slot) : Outcome :=
  match world.problemWith slot with
  | some reason => refuse world reason
  | none =>
    let booking : Booking := { number := world.nextNumber, customer := customer, slot := slot }
    { returned := .booked booking.number,
      announced := [.confirmationSent booking.number customer],
      world := { bookings := world.bookings ++ [booking], nextNumber := world.nextNumber + 1 } }

/-- Cancel a booking. Its slot can be booked again. Its number is not given
out again. -/
@[action "cancel booking {number}"]
def World.cancel (world : World) (number : Nat) : Outcome :=
  match world.find number with
  | none => refuse world .unknownBooking
  | some booking =>
    { returned := .cancelled,
      announced := [.cancellationSent number booking.customer],
      world := { world with bookings := world.bookings.filter fun other => other.number != number } }

/-- Everything that can be done to the system. Scenarios are made of these, and
every driver must be able to carry out each one on the real thing. -/
declare_actions

/-! ## 5. Who can see what

The world itself cannot be seen from outside. Each observer below says what
can, and every driver has to report it after each step. -/

/-- The practitioner's calendar: the day's bookings, earliest first. -/
structure Calendar where
  bookings : List Booking
deriving Repr, DecidableEq

@[observer] def calendar : Reglur.Observer World Calendar where
  name := "the calendar"
  sees world :=
    { bookings := world.bookings.mergeSort fun one other => one.slot.start ≤ other.slot.start }

/-- What the front desk sees at a glance. -/
structure FrontDesk where
  bookings      : Nat           -- how many there are
  bookedMinutes : Nat
  nextOpening   : Option Time   -- when the earliest free quarter hour starts, if there is one
deriving Repr, DecidableEq

@[observer] def frontDesk : Reglur.Observer World FrontDesk where
  name := "the front desk"
  sees world :=
    { bookings := world.bookings.length,
      bookedMinutes := (world.bookings.map fun booking => booking.slot.length).sum,
      nextOpening := (world.openings quarter opens).head?.map fun slot => slot.start }

end Appointments
