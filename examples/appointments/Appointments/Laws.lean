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
  numbered : ∀ booking ∈ world.bookings, booking.number < world.nextNumber

/-! ## Stepping stones -/

/-- A slot with no problem is one that fits the day and overlaps nothing. -/
theorem World.problemWith_none {world : World} {slot : Slot}
    (h : world.problemWith slot = none) :
    validLength slot.length = true ∧ slot.start % quarter = 0
      ∧ opens ≤ slot.start ∧ slot.finish ≤ closes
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
    obtain ⟨hlength, hquarter, hopens, hcloses, hfree⟩ := World.problemWith_none hfine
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
      have := h.numbered one hone
      subst hother
      simp only [ne_eq]
      omega
    · intro booking hbooking
      simp only [List.mem_append, List.mem_singleton] at hbooking
      rcases hbooking with hold | rfl
      · have := h.numbered booking hold
        simp only
        omega
      · simp

theorem cancel_sound (world : World) (number : Nat) (h : world.Sound) :
    (world.cancel number).world.Sound := by
  unfold World.cancel
  split
  · exact h
  · exact
      ⟨h.apart.filter _,
       fun booking hbooking => h.fits booking (List.mem_filter.mp hbooking).1,
       h.distinct.filter _,
       fun booking hbooking => h.numbered booking (List.mem_filter.mp hbooking).1⟩

/-! ## The laws -/

/-- A new day is sound. -/
theorem fresh_sound : World.fresh.Sound :=
  ⟨by simp [World.fresh], by simp [World.fresh], by simp [World.fresh], by simp [World.fresh]⟩

/-- Looking for openings changes nothing. -/
theorem search_changes_nothing (world : World) (length : Nat) (notBefore : Time) :
    (world.search length notBefore).world = world := by
  unfold World.search
  split <;> rfl

/-- No action can turn a sound day into a broken one. So no two bookings ever
overlap, and every booking fits inside opening hours. -/
theorem stays_sound (world : World) (action : Action) (h : world.Sound) :
    (perform world action).world.Sound := by
  cases action with
  | search length notBefore =>
    show (world.search length notBefore).world.Sound
    rw [search_changes_nothing]
    exact h
  | book customer slot => exact book_sound world customer slot h
  | cancel number => exact cancel_sound world number h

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
  all_goals simp only [perform, World.search, World.book, World.cancel, refuse] at h ⊢
  all_goals repeat' split
  all_goals simp_all

/-- A refused action announces nothing. -/
theorem refused_announces_nothing (world : World) (action : Action) (reason : Refusal)
    (h : (perform world action).returned = .refused reason) :
    (perform world action).announced = [] := by
  cases action
  all_goals simp only [perform, World.search, World.book, World.cancel, refuse] at h ⊢
  all_goals repeat' split
  all_goals simp_all

/-- Whatever a search offers can be booked, as long as nothing else happens in
between. -/
theorem offered_can_be_booked (world : World) (length : Nat) (notBefore : Time)
    (slots : List Slot) (slot : Slot) (customer : String)
    (hoffered : (world.search length notBefore).returned = .offered slots)
    (hslot : slot ∈ slots) :
    (world.book customer slot).returned = .booked world.nextNumber := by
  unfold World.search at hoffered
  split at hoffered
  · simp [refuse] at hoffered
  · simp only [Returned.offered.injEq] at hoffered
    subst hoffered
    have hopening := List.mem_of_mem_take hslot
    simp only [World.openings, List.mem_filter, Bool.and_eq_true, Option.isNone_iff_eq_none]
      at hopening
    simp [World.book, hopening.2.2]

/-- Whatever a search offers has the length that was asked for, and starts no
earlier than was asked. -/
theorem offered_is_what_was_asked (world : World) (length : Nat) (notBefore : Time)
    (slots : List Slot) (slot : Slot)
    (hoffered : (world.search length notBefore).returned = .offered slots)
    (hslot : slot ∈ slots) :
    slot.length = length ∧ notBefore ≤ slot.start := by
  unfold World.search at hoffered
  split at hoffered
  · simp [refuse] at hoffered
  · simp only [Returned.offered.injEq] at hoffered
    subst hoffered
    have hopening := List.mem_of_mem_take hslot
    simp only [World.openings, List.mem_filter, List.mem_map, Bool.and_eq_true,
      decide_eq_true_eq] at hopening
    obtain ⟨⟨start, _, rfl⟩, hlater, _⟩ := hopening
    exact ⟨rfl, hlater⟩

end Appointments
