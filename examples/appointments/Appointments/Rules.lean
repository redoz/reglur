import Reglur

/-!
# Booking appointments

One practitioner, day after day. A customer searches a day for openings of a
given length, picks one of those offered, and books it. Between the search and
the booking someone else may have taken it. Time passes: what has started can
no longer be booked or cancelled, and a reminder goes out a day ahead.

How to read this file, top to bottom:

1. The day
2. The model: the rules' record of what the system remembers
3. What an action hands back and announces
4. The actions
5. Who can see what

What the system should do in particular situations is in `Scenarios.lean`.
The things that must always be true are in `Laws.lean`.

Not described here:

* More than one practitioner.
* How the system knows who is asking. Every action that needs it says which
  customer it is done as, and the rules take that for granted.

Every action here happens on its own. Two customers booking at the very same
moment is something a scenario says, with `together`: the rules then allow
whatever one of them coming first would give.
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

/-- A point in time: minutes since midnight on the day the system started. -/
abbrev Moment := Nat

/-- `hours 2` is two hours, in minutes. -/
def hours (count : Nat) : Nat := count * 60

/-- `days 2` is two days, in minutes. -/
def days (count : Nat) : Nat := count * hours 24

/-- How long before an appointment its reminder goes out, in minutes. -/
def reminderNotice : Nat := hours 24

/-- A stretch of one day: which day, when it starts and how many minutes it
lasts. Day 0 is the day the system started, day 1 the day after. -/
structure Slot where
  day    : Nat
  start  : Time
  length : Nat
deriving Repr, DecidableEq, Inhabited

namespace Slot

def finish (slot : Slot) : Time := slot.start + slot.length

/-- The moment the slot starts. -/
def begins (slot : Slot) : Moment := days slot.day + slot.start

/-- Two slots overlap when they are on the same day and each starts before the
other has finished. Slots that only touch, one ending as the other starts, do
not. -/
def overlaps (one other : Slot) : Bool :=
  one.day == other.day && one.start < other.finish && other.start < one.finish

end Slot

/-- Every time an appointment could start: each quarter hour from opening. -/
def startTimes : List Time :=
  (List.range ((closes - opens) / quarter)).map fun step => opens + step * quarter

/-! ## 2. The model: the rules' record of what the system remembers -/

/-- A booking's number. The system picks it, so the rules cannot know what it
will be. They count instead: the first booking made is 1, the next is 2. The
runner works out which of the system's numbers goes with which. -/
abbrev BookingNumber := Reglur.Handle "booking"

/-- A customer's name. Each run of a scenario has customers of its own: "Jane"
in one run is not "Jane" in another, even on a system they share. The runner
sees to that, so a scenario just writes `"Jane"`. -/
abbrev Customer := Reglur.OwnName "customer"

@[entity number]
structure Booking where
  number   : BookingNumber
  customer : Customer
  slot     : Slot
deriving Repr, DecidableEq

/-- What the rules say one calendar holds. The value after each `:=` is what a
new calendar has: no bookings, and a clock that reads eight in the morning on
day 0. Every scenario starts from a fresh model of its own, so on a system
that many scenarios share, each has a calendar to itself. -/
structure Model where
  bookings   : List Booking := []   -- in the order they were made
  nextNumber : Nat := 1             -- how the rules will count the next booking
  clock      : Moment := time 8 0   -- what time it is now
deriving Repr, DecidableEq

/-! ## 3. What an action hands back and announces -/

inductive Refusal where
  | invalidLength    -- not a whole number of quarter hours, or too long
  | offTheGrid       -- does not start on a quarter hour
  | outsideHours     -- starts before opening or ends after closing
  | inThePast        -- has already started
  | taken            -- overlaps a booking that is already there
  | unknownBooking
  | notYours         -- the booking belongs to another customer
  | alreadyStarted   -- too late to cancel
deriving Repr, DecidableEq

inductive Returned where
  | offered (slots : List Slot)   -- the openings found, earliest first
  | booked (number : BookingNumber)
  | cancelled
  | waited
  | refused (reason : Refusal)
deriving Repr, DecidableEq

/-- What the system sends out to a customer. -/
inductive Notice where
  | confirmationSent (number : BookingNumber) (customer : Customer)
  | cancellationSent (number : BookingNumber) (customer : Customer)
  | reminderSent (number : BookingNumber) (customer : Customer)
deriving Repr, DecidableEq

/-- What an action hands back, what it announces, and the model it leaves. -/
abbrev Outcome := Reglur.Outcome Model Returned Notice

/-- A refusal changes nothing and announces nothing. -/
def refuse (model : Model) (reason : Refusal) : Outcome :=
  { returned := .refused reason, announced := [], model := model }

namespace Model

/-- Which day it is now. -/
def today (model : Model) : Nat := model.clock / days 1

/-- What time of day it is now. -/
def timeOfDay (model : Model) : Time := model.clock % days 1

/-- Whether nothing that is booked overlaps the slot. -/
def free (model : Model) (slot : Slot) : Bool :=
  model.bookings.all fun booking => !booking.slot.overlaps slot

def find (model : Model) (number : BookingNumber) : Option Booking :=
  model.bookings.find? fun booking => booking.number == number

/-- Why a slot cannot be booked, if it cannot. The reasons are tried in this
order, and the first that applies is the one given. -/
def problemWith (model : Model) (slot : Slot) : Option Refusal :=
  if !validLength slot.length then some .invalidLength
  else if slot.start % quarter != 0 then some .offTheGrid
  else if slot.start < opens || slot.finish > closes then some .outsideHours
  else if slot.begins < model.clock then some .inThePast
  else if !model.free slot then some .taken
  else none

/-- Every slot of the given length on the given day that could be booked right
now and does not start before `notBefore`, earliest first. -/
def openings (model : Model) (day : Nat) (length : Nat) (notBefore : Time) : List Slot :=
  (startTimes.map fun start => ({ day := day, start := start, length := length } : Slot)).filter
    fun slot => slot.start ≥ notBefore && (model.problemWith slot).isNone

/-- The bookings whose reminder falls due while the given number of minutes
pass, earliest appointment first. A reminder is due at the moment that is
`reminderNotice` before the appointment starts. A booking made later than that
gets no reminder. -/
def remindersDue (model : Model) (minutes : Nat) : List Booking :=
  (model.bookings.filter fun booking =>
      model.clock + reminderNotice < booking.slot.begins
        && booking.slot.begins ≤ model.clock + minutes + reminderNotice).mergeSort
    fun one other => one.slot.begins ≤ other.slot.begins

end Model

/-! ## 4. The actions -/

/-- Look for openings on one day. The earliest few are offered. Looking changes
nothing, so an offer is not a promise: someone else may book the slot first. -/
@[action "search day {day} for {length} minutes, not before {notBefore}"]
def Model.search (model : Model) (day : Nat) (length : Nat) (notBefore : Time) : Outcome :=
  if !validLength length then refuse model .invalidLength
  else
    { returned := .offered ((model.openings day length notBefore).take offers),
      announced := [], model := model }

/-- Book a slot as the given customer. It need not be one that was offered:
any slot that is still free, has not started, is inside opening hours and on
the quarter hour will do. -/
@[action "{as} books an appointment"]
def Model.book (model : Model) (as : Customer) (slot : Slot) : Outcome :=
  match model.problemWith slot with
  | some reason => refuse model reason
  | none =>
    let booking : Booking := { number := ⟨model.nextNumber⟩, customer := as, slot := slot }
    { returned := .booked booking.number,
      announced := [.confirmationSent booking.number as],
      model := { model with
        bookings := model.bookings ++ [booking], nextNumber := model.nextNumber + 1 } }

/-- Cancel a booking as the given customer. Only the customer who made a
booking can cancel it, and only before it starts. Its slot can be booked
again. Its number is not given out again. -/
@[action "{as} cancels booking {number}"]
def Model.cancel (model : Model) (as : Customer) (number : BookingNumber) : Outcome :=
  match model.find number with
  | none => refuse model .unknownBooking
  | some booking =>
    if booking.customer != as then refuse model .notYours
    else if booking.slot.begins ≤ model.clock then refuse model .alreadyStarted
    else
      { returned := .cancelled,
        announced := [.cancellationSent number booking.customer],
        model := { model with bookings := model.bookings.filter fun other => other.number != number } }

/-- Let time pass. Nobody does anything meanwhile, but the system sends every
reminder that falls due. -/
@[event "time passes: {minutes} min"]
def Model.wait (model : Model) (minutes : Nat) : Outcome :=
  { returned := .waited,
    announced := (model.remindersDue minutes).map fun booking =>
      .reminderSent booking.number booking.customer,
    model := { model with clock := model.clock + minutes } }

/-- Everything that can be done to the system. Scenarios are made of these, and
every driver must be able to carry out each one on the real thing. -/
declare_actions

def customer (who : Customer) : Reglur.Participant := ⟨"Customer", some who.text⟩

def participants : Reglur.Participants Action Notice where
  system := "Appointments"
  requester
    | .book who _ | .cancel who _ => some (customer who)
    | .search .. => some { role := "Customer" }
    | .wait _ => none
  notification
    | .confirmationSent number who => ⟨customer who, s!"Confirmation for booking {number.index}"⟩
    | .cancellationSent number who => ⟨customer who, s!"Cancellation for booking {number.index}"⟩
    | .reminderSent number who => ⟨customer who, s!"Reminder for booking {number.index}"⟩

/-! ## 5. Who can see what

What the system remembers cannot be seen from outside. Each observer below says what
can, and every driver has to report it after each step. -/

/-- The practitioner's calendar: every booking, earliest first. -/
structure Calendar where
  bookings : List Booking
deriving Repr, DecidableEq

@[observer] def calendar : Reglur.Observer Model Calendar where
  name := "the calendar"
  sees model :=
    { bookings := model.bookings.mergeSort fun one other => one.slot.begins ≤ other.slot.begins }

/-- What the front desk sees at a glance. -/
structure FrontDesk where
  day           : Nat           -- which day it is
  time          : Time          -- what time of day it is
  bookings      : Nat           -- how many there are, on any day
  bookedMinutes : Nat
  nextOpening   : Option Time   -- when today's earliest free quarter hour starts, if there is one
deriving Repr, DecidableEq

@[observer] def frontDesk : Reglur.Observer Model FrontDesk where
  name := "the front desk"
  sees model :=
    { day := model.today,
      time := model.timeOfDay,
      bookings := model.bookings.length,
      bookedMinutes := (model.bookings.map fun booking => booking.slot.length).sum,
      nextOpening := (model.openings model.today quarter opens).head?.map fun slot => slot.start }

end Appointments
