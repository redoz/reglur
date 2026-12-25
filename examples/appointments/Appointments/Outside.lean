import Reglur
import Appointments.Rules

/-!
# The laws, as seen from outside

`Laws.lean` proves things about the rules. The laws here are statements about
one step as anyone can see it: the action, what it handed back and announced,
and what the calendar and the front desk showed before and after. None of them
mentions the model, so each can be held against the real system directly.

They come in two groups, and the title of each says which.

* **always**: what must be true whatever happens. These say nothing about
  what the right answer to a request is.
* **exactly**: what a request gives. Together these pin every answer down,
  which makes them the rules over again, written as statements.

How to read this file, top to bottom:

1. What is seen
2. What must always be true
3. What each request gives exactly
-/

namespace Appointments

open Lean

/-! ## 1. What is seen -/

deriving instance FromJson for Slot, Booking, Calendar, FrontDesk, Refusal, Returned, Notice, Action

/-- What the observers show at one moment. -/
structure Seen where
  calendar : Calendar
  frontDesk : FrontDesk
deriving DecidableEq

/-- One step, as seen from outside. -/
structure Step where
  action : Action
  returned : Returned
  announced : List Notice
  before : Seen
  after : Seen

namespace Seen

def read (views : List (String × Json)) : Except String Seen := do
  let view (observer : String) : Except String Json :=
    match views.lookup observer with
    | some view => .ok view
    | none => .error s!"nothing seen by {observer}"
  return {
    calendar := ← fromJson? (← view "the calendar")
    frontDesk := ← fromJson? (← view "the front desk")
  }

/-- The moment it is. -/
def now (seen : Seen) : Moment := days seen.frontDesk.day + seen.frontDesk.time

def bookings (seen : Seen) : List Booking := seen.calendar.bookings

/-- Whether nothing on the calendar overlaps the slot. -/
def free (seen : Seen) (slot : Slot) : Bool :=
  seen.bookings.all fun booking => ! booking.slot.overlaps slot

def find (seen : Seen) (number : BookingNumber) : Option Booking :=
  seen.bookings.find? fun booking => booking.number == number

end Seen

/-- A law about what the observers show after any step, single or together. -/
def stateLaw (title : String) (holds : Seen → Bool) : Reglur.Law :=
  Reglur.Law.ofCheck title fun seen => do return some (holds (← Seen.read seen.after))

/-- A law about one step. It has nothing to say about steps taken together. -/
def stepLaw (title : String) (holds : Step → Option Bool) : Reglur.Law :=
  (Reglur.Law.ofCheck title fun seen => do
    let some action := seen.action
      | return none
    let announced ← if seen.announced.isNull then pure [] else fromJson? seen.announced
    let step : Step := {
      action := ← fromJson? action
      returned := ← fromJson? seen.returned
      announced := announced
      before := ← Seen.read seen.before
      after := ← Seen.read seen.after
    }
    return holds step)

/-- Whether every pair in a list, earlier and later, is as it should be. -/
def allPairs {α : Type} (holds : α → α → Bool) : List α → Bool
  | [] => true
  | first :: rest => rest.all (holds first) && allPairs holds rest

/-! ## 2. What must always be true -/

def alwaysLaws : List Reglur.Law := [
  stateLaw "always: no two bookings overlap" fun seen =>
    allPairs (fun one other => ! one.slot.overlaps other.slot) seen.bookings,

  stateLaw "always: every booking fits the day" fun seen =>
    seen.bookings.all fun booking =>
      validDuration booking.slot.duration && booking.slot.start % quarter == 0
        && opens ≤ booking.slot.start && booking.slot.finish ≤ closes,

  stateLaw "always: no two bookings share a number" fun seen =>
    allPairs (fun one other => one.number != other.number) seen.bookings,

  stateLaw "always: the calendar lists appointments earliest first" fun seen =>
    allPairs (fun one other => one.slot.begins ≤ other.slot.begins) seen.bookings,

  stateLaw "always: the front desk counts every booking and its minutes" fun seen =>
    seen.frontDesk.bookings == seen.bookings.length
      && seen.frontDesk.bookedMinutes == (seen.bookings.map (·.slot.duration)).sum,

  stepLaw "always: a refusal changes nothing and announces nothing" fun step =>
    match step.returned with
    | .refused _ => step.after == step.before && step.announced.isEmpty
    | _ => none,

  stepLaw "always: searching changes nothing and announces nothing" fun step =>
    match step.action with
    | .search .. => step.after == step.before && step.announced.isEmpty
    | _ => none,

  stepLaw "always: the clock moves only by waiting, and by as much as was waited" fun step =>
    match step.action with
    | .wait minutes => step.after.now == step.before.now + minutes
    | _ => step.after.now == step.before.now,

  stepLaw "always: a booking goes away only when its own customer cancels it" fun step =>
    step.before.bookings.all fun booking =>
      step.after.bookings.contains booking
        || (step.action == .cancel booking.customer booking.number && step.returned == .cancelled),

  stepLaw "always: a booking appears only when it is booked, as asked, with a number not in use"
    fun step =>
      step.after.bookings.all fun booking =>
        step.before.bookings.contains booking
          || (step.action == .book booking.customer booking.slot
            && step.returned == .booked booking.number && (step.before.find booking.number).isNone),

  stepLaw "always: what is offered is free, as long as asked, in order, and at most three"
    fun step =>
      match step.action, step.returned with
      | .search day duration notBefore, .offered slots =>
        slots.length ≤ offers && allPairs (fun one other => one.start < other.start) slots
          && slots.all fun slot =>
            slot.day == day && slot.duration == duration && notBefore ≤ slot.start
              && slot.start % quarter == 0 && opens ≤ slot.start && slot.finish ≤ closes
              && step.before.now ≤ slot.begins && step.before.free slot
      | _, _ => none,

  stepLaw "always: a notice is about a booking that is there, and goes to its customer" fun step =>
    step.announced.all fun notice =>
      match notice with
      | .confirmationSent number customer => (step.after.find number).any (·.customer == customer)
      | .cancellationSent number customer | .reminderSent number customer =>
        (step.before.find number).any (·.customer == customer)
]

/-! ## 3. What each request gives exactly -/

/-- Why a slot cannot be booked, if it cannot: the first reason that applies. -/
def Seen.problemWith (seen : Seen) (slot : Slot) : Option Refusal :=
  if ! validDuration slot.duration then
    some .invalidDuration
  else if slot.start % quarter != 0 then
    some .offTheGrid
  else if slot.start < opens || slot.finish > closes then
    some .outsideHours
  else if slot.begins < seen.now then
    some .inThePast
  else if ! seen.free slot then
    some .taken
  else
    none

/-- Every slot of a duration that could be booked on a day, earliest first. -/
def Seen.openings (seen : Seen) (day duration : Nat) (notBefore : Time) : List Slot :=
  (startTimes.map fun start => ({ day, start, duration } : Slot)).filter fun slot =>
    slot.start ≥ notBefore && (seen.problemWith slot).isNone

def exactlyLaws : List Reglur.Law := [
  stepLaw "exactly: a search offers the three earliest openings" fun step =>
    match step.action with
    | .search day duration notBefore =>
      if ! validDuration duration then
        step.returned == .refused .invalidDuration
      else
        step.returned == .offered ((step.before.openings day duration notBefore).take offers)
    | _ => none,

  stepLaw
    "exactly: a slot is booked when nothing is wrong with it, and refused for the first thing that \
      is"
    fun step =>
      match step.action with
      | .book customer slot =>
        match step.before.problemWith slot, step.returned with
        | some reason, returned => returned == .refused reason
        | none, .booked number =>
          step.announced == [.confirmationSent number customer]
            && step.after.bookings.length == step.before.bookings.length + 1
        | none, _ => false
      | _ => none,

  stepLaw "exactly: a booking is cancelled by its customer before it starts, and refused otherwise"
    fun step =>
      match step.action with
      | .cancel customer number =>
        match step.before.find number with
        | none => step.returned == .refused .unknownBooking
        | some booking =>
          if booking.customer != customer then
            step.returned == .refused .notYours
          else if booking.slot.begins ≤ step.before.now then
            step.returned == .refused .alreadyStarted
          else
            step.returned == .cancelled && step.announced == [.cancellationSent number customer]
              && step.after.bookings == step.before.bookings.filter (·.number != number)
      | _ => none,

  stepLaw "exactly: waiting sends the reminders that fall due, earliest appointment first"
    fun step =>
      match step.action with
      | .wait minutes =>
        let due :=
          step.before.bookings.filter fun booking =>
            step.before.now + reminderNotice < booking.slot.begins
              && booking.slot.begins ≤ step.before.now + minutes + reminderNotice
        step.returned == .waited
          && step.announced == due.map fun booking => .reminderSent booking.number booking.customer
      | _ => none,

  stateLaw "exactly: the front desk shows today's earliest quarter hour that can still be booked"
    fun seen =>
      seen.frontDesk.nextOpening
        == (seen.openings seen.frontDesk.day quarter opens).head?.map (·.start)
]

/-- Every law stated over what can be seen from outside. -/
def outsideLaws : List Reglur.Law := alwaysLaws ++ exactlyLaws

end Appointments
