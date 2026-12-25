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
structure Model.Sound (model : Model) : Prop where
  /-- No two bookings overlap. -/
  apart : model.bookings.Pairwise fun one other => one.slot.overlaps other.slot = false
  /--
  Every booking lasts whole quarter hours, starts on one, and is inside
  opening hours.
  -/
  fits
    : ∀ booking ∈ model.bookings,
      validDuration booking.slot.duration = true ∧ booking.slot.start % quarter = 0
        ∧ opens ≤ booking.slot.start ∧ booking.slot.finish ≤ closes
  /-- No two bookings share a number. -/
  distinct : model.bookings.Pairwise fun one other => one.number ≠ other.number
  /-- Every booking's number has already been given out. -/
  numbered : ∀ booking ∈ model.bookings, booking.number.index < model.nextNumber

/-! ## Stepping stones -/

/-- A slot with no problem is one that fits the day and overlaps nothing. -/
theorem Model.problemWith_none {model : Model} {slot : Slot} (h : model.problemWith slot = none)
    : validDuration slot.duration = true ∧ slot.start % quarter = 0 ∧ opens ≤ slot.start
      ∧ slot.finish ≤ closes ∧ model.clock ≤ slot.begins
      ∧ ∀ booking ∈ model.bookings, booking.slot.overlaps slot = false := by
  unfold Model.problemWith at h
  repeat' split at h
  all_goals simp_all [Model.free]

theorem book_sound (model : Model) (customer : Customer) (slot : Slot) (h : model.Sound)
    : (model.book customer slot).model.Sound := by
  unfold Model.book
  split
  · exact h
  · next hfine =>
      obtain ⟨hduration, hquarter, hopens, hcloses, _, hfree⟩ := Model.problemWith_none hfine
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [List.pairwise_append, List.pairwise_cons, List.mem_singleton]
        exact ⟨h.apart, by simp, fun one hone other hother => hother ▸ hfree one hone⟩
      · intro booking hbooking
        simp only [List.mem_append, List.mem_singleton] at hbooking
        rcases hbooking with hold | rfl
        · exact h.fits booking hold
        · exact ⟨hduration, hquarter, hopens, hcloses⟩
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

theorem cancel_sound
    (model : Model) (customer : Customer) (number : BookingNumber) (h : model.Sound)
    : (model.cancel customer number).model.Sound := by
  unfold Model.cancel
  repeat' split
  all_goals
    first
    | exact h
    | exact ⟨
        h.apart.filter _,
        fun booking hbooking => h.fits booking (List.mem_filter.mp hbooking).1,
        h.distinct.filter _,
        fun booking hbooking => h.numbered booking (List.mem_filter.mp hbooking).1
      ⟩

/-- Time passing leaves the bookings as they are. -/
theorem wait_sound (model : Model) (minutes : Nat) (h : model.Sound)
    : (model.wait minutes).model.Sound :=
  ⟨h.apart, h.fits, h.distinct, h.numbered⟩

/-- Two bookings with the same number are the same booking. -/
theorem same_number_same_booking
    {bookings : List Booking} (h : bookings.Pairwise fun one other => one.number ≠ other.number)
    {one other : Booking}
    (hone : one ∈ bookings) (hother : other ∈ bookings) (hsame : one.number = other.number)
    : one = other := by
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
theorem fresh_sound : Model.fresh.Sound :=
  ⟨by simp [Model.fresh], by simp [Model.fresh], by simp [Model.fresh], by simp [Model.fresh]⟩

/-- Looking for openings changes nothing. -/
theorem search_changes_nothing (model : Model) (day duration : Nat) (notBefore : Time)
    : (model.search day duration notBefore).model = model := by
  unfold Model.search
  split <;> rfl

/--
No action can turn a sound day into a broken one. So no two bookings ever
overlap, and every booking fits inside opening hours.
-/
theorem stays_sound (model : Model) (action : Action) (h : model.Sound)
    : (perform model action).model.Sound := by
  cases action with
  | search day duration notBefore =>
    show (model.search day duration notBefore).model.Sound
    rw [search_changes_nothing]
    exact h
  | book customer slot => exact book_sound model customer slot h
  | cancel customer number => exact cancel_sound model customer number h
  | wait minutes => exact wait_sound model minutes h

/--
Whatever is done to a new day, and however much of it, the day stays
sound. This holds at every step of every scenario.
-/
theorem always_sound (actions : List Action) : (Reglur.after perform Model.fresh actions).Sound :=
  Reglur.always fresh_sound stays_sound actions

/-- A refused action changes nothing at all. -/
theorem refused_changes_nothing
    (model : Model) (action : Action) (reason : Refusal)
    (h : (perform model action).returned = .refused reason)
    : (perform model action).model = model := by
  cases action
  all_goals simp only [perform, Model.search, Model.book, Model.cancel, Model.wait, refuse] at h ⊢
  all_goals repeat' split
  all_goals simp_all

/-- A refused action announces nothing. -/
theorem refused_announces_nothing
    (model : Model) (action : Action) (reason : Refusal)
    (h : (perform model action).returned = .refused reason)
    : (perform model action).announced = [] := by
  cases action
  all_goals simp only [perform, Model.search, Model.book, Model.cancel, Model.wait, refuse] at h ⊢
  all_goals repeat' split
  all_goals simp_all

/--
Whatever a search offers can be booked, as long as nothing else happens in
between.
-/
theorem offered_can_be_booked
    (model : Model) (day duration : Nat) (notBefore : Time) (slots : List Slot) (slot : Slot)
    (customer : Customer)
    (hoffered : (model.search day duration notBefore).returned = .offered slots)
    (hslot : slot ∈ slots)
    : (model.book customer slot).returned = .booked ⟨model.nextNumber⟩ := by
  unfold Model.search at hoffered
  split at hoffered
  · simp [refuse] at hoffered
  · simp only [Returned.offered.injEq] at hoffered
    subst hoffered
    have hopening := List.mem_of_mem_take hslot
    simp only [Model.openings, List.mem_filter, Bool.and_eq_true, Option.isNone_iff_eq_none]
      at hopening
    simp [Model.book, hopening.2.2]

/--
Whatever a search offers is on the day and has the duration that was asked
for, and starts no earlier than was asked.
-/
theorem offered_is_what_was_asked
    (model : Model) (day duration : Nat) (notBefore : Time) (slots : List Slot) (slot : Slot)
    (hoffered : (model.search day duration notBefore).returned = .offered slots)
    (hslot : slot ∈ slots)
    : slot.day = day ∧ slot.duration = duration ∧ notBefore ≤ slot.start := by
  unfold Model.search at hoffered
  split at hoffered
  · simp [refuse] at hoffered
  · simp only [Returned.offered.injEq] at hoffered
    subst hoffered
    have hopening := List.mem_of_mem_take hslot
    simp only [Model.openings, List.mem_filter, List.mem_map, Bool.and_eq_true, decide_eq_true_eq]
      at hopening
    obtain ⟨⟨start, _, rfl⟩, hlater, _⟩ := hopening
    exact ⟨rfl, rfl, hlater⟩

/-- The clock never goes back. -/
theorem clock_never_goes_back (model : Model) (action : Action)
    : model.clock ≤ (perform model action).model.clock := by
  cases action
  all_goals simp only [perform, Model.search, Model.book, Model.cancel, Model.wait, refuse]
  all_goals repeat' split
  all_goals simp

/-- Nothing is ever booked that has already started. -/
theorem booked_has_not_started
    (model : Model) (customer : Customer) (slot : Slot) (number : BookingNumber)
    (h : (model.book customer slot).returned = .booked number)
    : model.clock ≤ slot.begins := by
  unfold Model.book at h
  split at h
  · simp [refuse] at h
  · next hfine => exact (Model.problemWith_none hfine).2.2.2.2.1

/--
A booking leaves the calendar in one way only: the customer who made it
cancels it. No other customer, and nothing else that happens, can remove it.
-/
theorem only_the_owner_cancels
    (model : Model) (action : Action) (booking : Booking) (h : model.Sound)
    (hthere : booking ∈ model.bookings) (hgone : booking ∉ (perform model action).model.bookings)
    : action = .cancel booking.customer booking.number := by
  cases action with
  | search day duration notBefore =>
    have : (perform model (.search day duration notBefore)).model = model :=
      search_changes_nothing model day duration notBefore
    rw [this] at hgone
    exact absurd hthere hgone
  | book customer slot =>
    simp only [perform, Model.book, refuse] at hgone
    split at hgone
    · exact absurd hthere hgone
    · simp [hthere] at hgone
  | wait minutes =>
    exact absurd hthere hgone
  | cancel customer number =>
    simp only [perform, Model.cancel, refuse] at hgone
    split at hgone
    · exact absurd hthere hgone
    · next found hfound =>
        split at hgone
        · exact absurd hthere hgone
        · next howner =>
            split at hgone
            · exact absurd hthere hgone
            · have hnumber : booking.number = number := by simpa [hthere] using hgone
              have hfoundThere : found ∈ model.bookings := List.mem_of_find?_eq_some hfound
              have hfoundNumber : found.number = number := by simpa using List.find?_some hfound
              have hsame : booking = found :=
                same_number_same_booking h.distinct hthere hfoundThere
                  (hnumber.trans hfoundNumber.symm)
              have hcustomer : found.customer = customer := by simpa using howner
              subst hsame
              rw [hcustomer, hnumber]

end Appointments
