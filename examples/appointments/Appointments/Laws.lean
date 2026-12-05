import Reglur
import Appointments.Rules

/-!
# Things that must always be true

The scenarios in `Scenarios.lean` check particular situations. The statements
here are about every possible day and every possible action, and each one
comes with a proof that Lean has checked. A statement without a finished proof
would be marked `sorry`, and the build would warn about it.

The statements to read are the ones under "The laws". The ones under "Stepping
stones" exist only to make those proofs go through.
-/

namespace Appointments

/-! ## What "sound" means -/

/-- A day that makes sense. -/
structure World.Sound (world : World) : Prop where
  /-- No two bookings overlap. -/
  apart : world.bookings.Pairwise fun one other => one.slot.overlaps other.slot = false
  /-- Every booking lasts whole quarter hours, starts on one, and is inside
  opening hours. -/
  fits : ∀ booking ∈ world.bookings,
    validLength booking.slot.length = true ∧ booking.slot.start % quarter = 0
      ∧ opens ≤ booking.slot.start ∧ booking.slot.finish ≤ closes
  /-- No two bookings share a number. -/
  distinct : world.bookings.Pairwise fun one other => one.number ≠ other.number
  /-- Every booking's number has already been given out. -/
  numbered : ∀ booking ∈ world.bookings, booking.number.index < world.nextNumber

/-! ## Stepping stones -/

/-- A slot with no problem is one that fits the day and overlaps nothing. -/
theorem World.problemWith_none {world : World} {slot : Slot}
    (h : world.problemWith slot = none) :
    validLength slot.length = true ∧ slot.start % quarter = 0
      ∧ opens ≤ slot.start ∧ slot.finish ≤ closes
      ∧ world.clock ≤ slot.begins
      ∧ ∀ booking ∈ world.bookings, booking.slot.overlaps slot = false := by
  unfold World.problemWith at h
  repeat' split at h
  all_goals simp_all [World.free]

theorem book_sound (world : World) (customer : String) (slot : Slot) (h : world.Sound) :
    (world.book customer slot).world.Sound := by
  unfold World.book
  split
  · exact h
  · next hfine =>
    obtain ⟨hlength, hquarter, hopens, hcloses, _, hfree⟩ := World.problemWith_none hfine
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [List.pairwise_append, List.pairwise_cons, List.mem_singleton]
      exact ⟨h.apart, by simp, fun one hone other hother => hother ▸ hfree one hone⟩
    · intro booking hbooking
      simp only [List.mem_append, List.mem_singleton] at hbooking
      rcases hbooking with hold | rfl
      · exact h.fits booking hold
      · exact ⟨hlength, hquarter, hopens, hcloses⟩
    · simp only [List.pairwise_append, List.pairwise_cons, List.mem_singleton]
      refine ⟨h.distinct, by simp, fun one hone other hother => ?_⟩
      have hearlier := h.numbered one hone
      subst hother
      intro hsame
      rw [hsame] at hearlier
      exact Nat.lt_irrefl _ hearlier
    · intro booking hbooking
      simp only [List.mem_append, List.mem_singleton] at hbooking
      rcases hbooking with hold | rfl
      · have := h.numbered booking hold
        simp only
        omega
      · simp

theorem cancel_sound (world : World) (customer : String) (number : BookingNumber) (h : world.Sound) :
    (world.cancel customer number).world.Sound := by
  unfold World.cancel
  repeat' split
  all_goals first
    | exact h
    | exact
        ⟨h.apart.filter _,
         fun booking hbooking => h.fits booking (List.mem_filter.mp hbooking).1,
         h.distinct.filter _,
         fun booking hbooking => h.numbered booking (List.mem_filter.mp hbooking).1⟩

/-- Time passing leaves the bookings as they are. -/
theorem wait_sound (world : World) (minutes : Nat) (h : world.Sound) :
    (world.wait minutes).world.Sound :=
  ⟨h.apart, h.fits, h.distinct, h.numbered⟩

/-- Two bookings with the same number are the same booking. -/
theorem same_number_same_booking {bookings : List Booking}
    (h : bookings.Pairwise fun one other => one.number ≠ other.number)
    {one other : Booking} (hone : one ∈ bookings) (hother : other ∈ bookings)
    (hsame : one.number = other.number) : one = other := by
  induction h with
  | nil => cases hone
  | cons hhead _ ih =>
    rcases List.mem_cons.mp hone with rfl | honeLater
    · rcases List.mem_cons.mp hother with rfl | hotherLater
      · rfl
      · exact absurd hsame (hhead _ hotherLater)
    · rcases List.mem_cons.mp hother with rfl | hotherLater
      · exact absurd hsame.symm (hhead _ honeLater)
      · exact ih honeLater hotherLater

/-! ## The laws -/

/-- A new day is sound. -/
theorem fresh_sound : World.fresh.Sound :=
  ⟨by simp [World.fresh], by simp [World.fresh], by simp [World.fresh], by simp [World.fresh]⟩

/-- Looking for openings changes nothing. -/
theorem search_changes_nothing (world : World) (day length : Nat) (notBefore : Time) :
    (world.search day length notBefore).world = world := by
  unfold World.search
  split <;> rfl

/-- No action can turn a sound day into a broken one. So no two bookings ever
overlap, and every booking fits inside opening hours. -/
theorem stays_sound (world : World) (action : Action) (h : world.Sound) :
    (perform world action).world.Sound := by
  cases action with
  | search day length notBefore =>
    show (world.search day length notBefore).world.Sound
    rw [search_changes_nothing]
    exact h
  | book customer slot => exact book_sound world customer slot h
  | cancel customer number => exact cancel_sound world customer number h
  | wait minutes => exact wait_sound world minutes h

/-- Whatever is done to a new day, and however much of it, the day stays
sound. This holds at every step of every scenario. -/
theorem always_sound (actions : List Action) :
    (Reglur.after perform World.fresh actions).Sound :=
  Reglur.always fresh_sound stays_sound actions

/-- A refused action changes nothing at all. -/
theorem refused_changes_nothing (world : World) (action : Action) (reason : Refusal)
    (h : (perform world action).returned = .refused reason) :
    (perform world action).world = world := by
  cases action
  all_goals simp only [perform, World.search, World.book, World.cancel, World.wait, refuse] at h ⊢
  all_goals repeat' split
  all_goals simp_all

/-- A refused action announces nothing. -/
theorem refused_announces_nothing (world : World) (action : Action) (reason : Refusal)
    (h : (perform world action).returned = .refused reason) :
    (perform world action).announced = [] := by
  cases action
  all_goals simp only [perform, World.search, World.book, World.cancel, World.wait, refuse] at h ⊢
  all_goals repeat' split
  all_goals simp_all

/-- Whatever a search offers can be booked, as long as nothing else happens in
between. -/
theorem offered_can_be_booked (world : World) (day length : Nat) (notBefore : Time)
    (slots : List Slot) (slot : Slot) (customer : String)
    (hoffered : (world.search day length notBefore).returned = .offered slots)
    (hslot : slot ∈ slots) :
    (world.book customer slot).returned = .booked ⟨world.nextNumber⟩ := by
  unfold World.search at hoffered
  split at hoffered
  · simp [refuse] at hoffered
  · simp only [Returned.offered.injEq] at hoffered
    subst hoffered
    have hopening := List.mem_of_mem_take hslot
    simp only [World.openings, List.mem_filter, Bool.and_eq_true, Option.isNone_iff_eq_none]
      at hopening
    simp [World.book, hopening.2.2]

/-- Whatever a search offers is on the day and has the length that was asked
for, and starts no earlier than was asked. -/
theorem offered_is_what_was_asked (world : World) (day length : Nat) (notBefore : Time)
    (slots : List Slot) (slot : Slot)
    (hoffered : (world.search day length notBefore).returned = .offered slots)
    (hslot : slot ∈ slots) :
    slot.day = day ∧ slot.length = length ∧ notBefore ≤ slot.start := by
  unfold World.search at hoffered
  split at hoffered
  · simp [refuse] at hoffered
  · simp only [Returned.offered.injEq] at hoffered
    subst hoffered
    have hopening := List.mem_of_mem_take hslot
    simp only [World.openings, List.mem_filter, List.mem_map, Bool.and_eq_true,
      decide_eq_true_eq] at hopening
    obtain ⟨⟨start, _, rfl⟩, hlater, _⟩ := hopening
    exact ⟨rfl, rfl, hlater⟩

/-- The clock never goes back. -/
theorem clock_never_goes_back (world : World) (action : Action) :
    world.clock ≤ (perform world action).world.clock := by
  cases action
  all_goals simp only [perform, World.search, World.book, World.cancel, World.wait, refuse]
  all_goals repeat' split
  all_goals simp

/-- Nothing is ever booked that has already started. -/
theorem booked_has_not_started (world : World) (customer : String) (slot : Slot)
    (number : BookingNumber)
    (h : (world.book customer slot).returned = .booked number) :
    world.clock ≤ slot.begins := by
  unfold World.book at h
  split at h
  · simp [refuse] at h
  · next hfine => exact (World.problemWith_none hfine).2.2.2.2.1

/-- A booking leaves the calendar in one way only: the customer who made it
cancels it. No other customer, and nothing else that happens, can remove it. -/
theorem only_the_owner_cancels (world : World) (action : Action) (booking : Booking)
    (h : world.Sound) (hthere : booking ∈ world.bookings)
    (hgone : booking ∉ (perform world action).world.bookings) :
    action = .cancel booking.customer booking.number := by
  cases action with
  | search day length notBefore =>
    have : (perform world (.search day length notBefore)).world = world :=
      search_changes_nothing world day length notBefore
    rw [this] at hgone
    exact absurd hthere hgone
  | book customer slot =>
    simp only [perform, World.book, refuse] at hgone
    split at hgone
    · exact absurd hthere hgone
    · simp [hthere] at hgone
  | wait minutes => exact absurd hthere hgone
  | cancel customer number =>
    simp only [perform, World.cancel, refuse] at hgone
    split at hgone
    · exact absurd hthere hgone
    · next found hfound =>
      split at hgone
      · exact absurd hthere hgone
      · next howner =>
        split at hgone
        · exact absurd hthere hgone
        · have hnumber : booking.number = number := by simpa [hthere] using hgone
          have hfoundThere : found ∈ world.bookings := List.mem_of_find?_eq_some hfound
          have hfoundNumber : found.number = number := by
            simpa using List.find?_some hfound
          have hsame : booking = found :=
            same_number_same_booking h.distinct hthere hfoundThere (hnumber.trans hfoundNumber.symm)
          have hcustomer : found.customer = customer := by simpa using howner
          subst hsame
          rw [hcustomer, hnumber]

end Appointments
