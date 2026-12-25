import Reglur
import Admission.Rules

/-!
# Proofs behind the admission laws

`Laws.lean` states the promises. Here we show how going down the line and
performing each action preserves them.
-/

namespace Admission

/-! ## Stepping stones -/

/-- Take some candidates away, and the rest may still run together. -/
theorem roomFor_of_sublist
    {resource : Resource} {few many : List Candidate}
    (h : few.Sublist many) (hmany : roomFor resource many = true)
    : roomFor resource few = true := by
  have husers : users resource few ≤ users resource many := h.countP_le
  have hkeepers : keepers resource few ≤ keepers resource many := h.countP_le
  cases hroom : resource.room <;> simp only [roomFor, hroom] at hmany ⊢ <;> simp_all <;> omega

theorem mayRunTogether_of_sublist
    {few many : List Candidate} (h : few.Sublist many) (hmany : mayRunTogether many = true)
    : mayRunTogether few = true := by
  simp only [mayRunTogether, List.all_eq_true] at hmany ⊢
  exact fun resource hresource => roomFor_of_sublist h (hmany resource hresource)

/-- One candidate on its own always fits. -/
theorem fits_alone (candidate : Candidate) : mayRunTogether [candidate] = true := by
  simp only [mayRunTogether, List.all_eq_true]
  intro resource _
  have hone : users resource [candidate] ≤ 1 := List.countP_le_length
  unfold roomFor
  split <;> simp [hone]

/-! ## The promises -/

/-- Those let in may run together with those already running. -/
theorem letIn_together (room : Nat)
    : ∀ (line running : List Candidate),
      mayRunTogether running = true → mayRunTogether (running ++ letIn room running line) = true
  | [], running, h => by simpa [letIn] using h
  | next :: rest, running, h => by
    unfold letIn
    split
    · next hfits =>
        have hnext : mayRunTogether (running ++ [next]) = true := by simp_all
        have := letIn_together room rest (running ++ [next]) hnext
        simpa [List.append_assoc] using this
    · exact letIn_together room rest running h

/--
Letting candidates in never takes the number running past the room there
is.
-/
theorem letIn_length (room : Nat)
    : ∀ (line running : List Candidate),
      (running ++ letIn room running line).length ≤ max running.length room
  | [], running => by
    simp only [letIn, List.append_nil]
    exact Nat.le_max_left _ _
  | next :: rest, running => by
    unfold letIn
    split
    · next hfits =>
        have hroom : running.length < room := by simp_all
        have := letIn_length room rest (running ++ [next])
        simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢
        omega
    · exact letIn_length room rest running

/--
Nobody is held back: once the line has been gone down, if there is still
room, then no candidate left in it would fit beside those running.
-/
theorem nobody_held_back (room : Nat)
    : ∀ (line running : List Candidate) (candidate : Candidate),
      candidate ∈ line → candidate ∉ letIn room running line
        → (running ++ letIn room running line).length < room
        → mayRunTogether (running ++ letIn room running line ++ [candidate]) = false
  | [], _, _, hmem, _, _ => by simp at hmem
  | next :: rest, running, candidate, hmem, hout, hroom => by
    unfold letIn at hout hroom ⊢
    split at hout
    · next hfits =>
        -- `next` was let in, so the candidate is someone behind it.
        simp only [hfits, ↓ reduceIte] at hroom ⊢
        have hbehind : candidate ∈ rest := by
          rcases List.mem_cons.mp hmem with rfl | hrest
          · exact absurd List.mem_cons_self hout
          · exact hrest
        have hstill : candidate ∉ letIn room (running ++ [next]) rest := fun hin =>
          hout (List.mem_cons_of_mem _ hin)
        have :=
          nobody_held_back room rest (running ++ [next]) candidate hbehind hstill
            (by simpa [List.append_assoc] using hroom)
        simpa [List.append_assoc] using this
    · next hfits =>
        simp only [hfits, Bool.false_eq_true, ↓ reduceIte] at hroom ⊢
        rcases List.mem_cons.mp hmem with rfl | hrest
        · -- The candidate itself was passed over. There was room, so it did not
          -- fit then, and it fits no better beside more.
          have hlength : running.length < room := by
            simp only [List.length_append] at hroom
            omega
          have hnot : mayRunTogether (running ++ [candidate]) ≠ true := by
            intro hfit
            exact hfits (by simp [hlength, hfit])
          cases hcase : mayRunTogether (running ++ letIn room running rest ++ [candidate])
          · rfl
          · exact absurd (mayRunTogether_of_sublist (by simp) hcase) hnot
        · exact nobody_held_back room rest running candidate hrest hout hroom

/--
When no one is running and there is room, at least the first candidate
in a nonempty line gets in.
-/
theorem nobody_left (room : Nat) (hroom : 0 < room)
    : ∀ (line : List Candidate), letIn room [] line = [] → line = []
  | [], _ => rfl
  | next :: rest, h => by simp [letIn, hroom, fits_alone] at h

/-! ## In every run -/

/-- A run that makes sense. -/
structure Model.Sound (model : Model) : Prop where
  /-- Those running may run together. -/
  together : mayRunTogether model.running = true
  /-- No more run than the limit. -/
  room : model.running.length ≤ model.limit
  /-- Nobody runs before the run has begun. -/
  quiet : model.phase = .notBegun → model.running = []
  /-- A run that has begun has room for someone. -/
  begun : model.phase ≠ .notBegun → 0 < model.limit
  /-- Only stopping or cancelling keeps a candidate from running. -/
  everyoneRan
    : model.phase = .ended → model.stopped = false → model.cancelled = false → model.line = []

theorem Model.room_le (model : Model) : model.room ≤ max model.running.length model.limit := by
  unfold Model.room
  repeat' split
  all_goals omega

/-- Going down the line keeps a run sound. -/
theorem carryOn_sound
    (model : Model)
    (said : List Notice) (htogether : mayRunTogether model.running = true)
    (hroom : model.running.length ≤ model.limit) (hunderWay : model.phase = .underWay)
    (hlimit : 0 < model.limit)
    : (carryOn model said).model.Sound := by
  have hafter := letIn_together model.room model.line model.running htogether
  have hlength := letIn_length model.room model.line model.running
  have hcap := model.room_le
  unfold carryOn
  simp only
  split
  · next hempty =>
      refine ⟨hafter, by simp only; omega, by simp, fun _ => hlimit, ?_⟩
      intro _ hstopped hcancelled
      -- No one is running and no one was let in. With room for someone, that
      -- can only be because the line was empty.
      have hnone : model.running = [] ∧ letIn model.room model.running model.line = [] := by
        simpa using hempty
      have hroomIs : model.room = model.limit := by
        simp only at hstopped hcancelled
        simp [Model.room, hstopped, hcancelled]
      have hline : model.line = [] :=
        nobody_left model.limit hlimit model.line (by
          have hentering := hnone.2
          rw [hroomIs, hnone.1] at hentering
          exact hentering)
      simp only [hnone.2, List.map_nil, List.append_nil]
      exact hline
  · exact ⟨
      hafter,
      by simp only; omega,
      fun h => absurd h (by simp [hunderWay]),
      fun _ => hlimit,
      fun h => absurd h (by simp [hunderWay])
    ⟩

/-- A run that has not begun is sound. -/
theorem fresh_sound : Model.fresh.Sound := ⟨
  by decide,
  by simp [Model.fresh],
  by simp [Model.fresh],
  by simp [Model.fresh],
  by simp [Model.fresh]
⟩

/-- Nothing that can happen to a run makes it stop being sound. -/
theorem stays_sound (model : Model) (action : Action) (h : model.Sound)
    : (perform model action).model.Sound := by
  have leaves : ∀ name lost, (model.leaves name lost).model.Sound := by
    intro name lost
    unfold Model.leaves
    split
    · exact h
    · next hgoing =>
        have hphase : model.phase = .underWay := by
          simp at hgoing
          exact hgoing.1
        exact carryOn_sound _ _ (mayRunTogether_of_sublist List.filter_sublist h.together)
          (Nat.le_trans (List.length_filter_le _ _) h.room) hphase (h.begun (by simp [hphase]))
  cases action with
  | run limit candidates =>
    show (model.run limit candidates).model.Sound
    unfold Model.run
    simp only
    split
    · exact h
    · next hbegin =>
        have hquiet : model.running = [] := h.quiet (by simp_all)
        have hpos : 0 < limit := Nat.pos_of_ne_zero fun hzero => hbegin (by simp [hzero])
        exact carryOn_sound _ _ (by simp [hquiet]; decide) (by simp [hquiet]) rfl hpos
  | finish name =>
    exact leaves name false
  | fault name =>
    exact leaves name true
  | endsCancelled name =>
    exact leaves name true
  | cancel =>
    exact ⟨
      h.together,
      h.room,
      h.quiet,
      h.begun,
      fun _ _ hcancelled => absurd (show true = false from hcancelled) (by decide)
    ⟩
  | stop =>
    exact ⟨
      h.together,
      h.room,
      h.quiet,
      h.begun,
      fun _ hstopped _ => absurd (show true = false from hstopped) (by decide)
    ⟩

/--
In every run, whatever happens and for however long: those running may
run together, and there are never more of them than the limit.
-/
theorem always_sound (actions : List Action) : (Reglur.after perform Model.fresh actions).Sound :=
  Reglur.always fresh_sound stays_sound actions

end Admission
