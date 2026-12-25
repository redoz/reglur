import Reglur
import EditHistory.Rules

/-!
# Things that must always be true

The examples in `Rules.lean` check particular cases. The statements here are
about every possible session and every possible action, and each one comes with
a proof that Lean has checked. A statement without a finished proof would be
marked `sorry`, and the build would warn about it.

The statements to read are the ones under "The laws". The ones under "Stepping
stones" exist only to make those proofs go through.
-/

namespace EditHistory

/-! ## What "sound" means -/

/-- Each edit starts from where the previous one ended. -/
def chained (start : Project) : List Edit → Bool
  | [] => true
  | edit :: rest => edit.before == start && chained edit.after rest

/--
A session that makes sense: the position is inside the history, the history
is not over its limit, the edits link up, the current project is the one the
position points at, and nothing was saved that has not happened yet.
-/
def Session.sound (s : Session) : Bool :=
  s.position ≤ s.edits.length && s.edits.length ≤ maxEdits && chained s.start s.edits
    && s.projectAt s.position == some s.current && s.savedRevision ≤ s.revision

#guard Session.blank.sound
#guard moved.sound
#guard branched.model.sound
#guard (Session.jumpTo moved 0).model.sound
#guard saved.sound

/-! ## Stepping stones -/

theorem Session.sound_iff (s : Session)
    : s.sound = true
      ↔ s.position ≤ s.edits.length ∧ s.edits.length ≤ maxEdits ∧ chained s.start s.edits = true
        ∧ s.projectAt s.position = some s.current ∧ s.savedRevision ≤ s.revision := by
  simp [Session.sound, and_assoc]

theorem Session.projectAt_eq (s : Session) (i : Nat)
    : s.projectAt i = if i = 0 then some s.start else (s.edits[i - 1]?).map (·.after) := by
  simp only [Session.projectAt, Session.stateAt]
  split <;> simp [Function.comp_def]

/--
In a linked-up history, each edit starts from the project at the position
just before it.
-/
theorem chained_before
    {start : Project} {edits : List Edit} (h : chained start edits)
    {i : Nat} {edit : Edit} (hi : edits[i]? = some edit)
    : (if i = 0 then some start else (edits[i - 1]?).map (·.after)) = some edit.before := by
  induction edits generalizing start i with
  | nil => simp at hi
  | cons first rest ih =>
    simp [chained] at h
    obtain ⟨hfirst, hrest⟩ := h
    cases i with
    | zero =>
      simp at hi
      simp [← hi, hfirst]
    | succ j =>
      simp at hi
      have hprev := ih hrest hi
      cases j with
      | zero => simpa using hprev
      | succ k => simpa using hprev

theorem Session.projectAt_before
    (s : Session) (hchain : chained s.start s.edits)
    {i : Nat} {edit : Edit} (hi : s.edits[i]? = some edit)
    : s.projectAt i = some edit.before := by
  rw [s.projectAt_eq, chained_before hchain hi]

/--
Cutting a linked-up history off at some position and adding one edit that
starts from the project at that position gives a linked-up history again.
-/
theorem chained_take_snoc
    {start : Project} {edits : List Edit} (h : chained start edits)
    {n : Nat} (hn : n ≤ edits.length)
    {edit : Edit}
    (hedit : (if n = 0 then some start else (edits[n - 1]?).map (·.after)) = some edit.before)
    : chained start (edits.take n ++ [edit]) := by
  induction edits generalizing start n with
  | nil =>
    simp at hn
    subst hn
    simp at hedit
    simp [chained, hedit]
  | cons first rest ih =>
    simp [chained] at h
    obtain ⟨hfirst, hrest⟩ := h
    cases n with
    | zero =>
      simp at hedit
      simp [chained, hedit]
    | succ m =>
      simp at hn
      simp only [List.take_succ_cons, List.cons_append, chained, hfirst, beq_self_eq_true,
        Bool.true_and]
      apply ih hrest hn
      cases m with
      | zero => simpa using hedit
      | succ k => simpa using hedit

theorem commit_sound (s : Session) (label : String) (changed : Project) (h : s.sound)
    : (commit s label changed).model.sound := by
  rw [Session.sound_iff] at h
  obtain ⟨hle, hmax, hchain, hcurrent, hsaved⟩ := h
  unfold commit
  split
  · rw [nothingHappens, Session.sound_iff]
    exact ⟨hle, hmax, hchain, hcurrent, hsaved⟩
  · dsimp only
    split
    · rw [Session.sound_iff]
      simp [Session.projectAt_eq, chained, maxEdits]
      omega
    · next hfull =>
        rw [Session.sound_iff]
        have hfrom := hcurrent
        rw [s.projectAt_eq] at hfrom
        refine ⟨by simp, ?_, ?_, ?_, by simp; omega⟩
        · simp at hfull ⊢
          omega
        · exact chained_take_snoc hchain hle hfrom
        · simp [Session.projectAt_eq]

theorem creating_sound (o : Outcome) (part : Nat) : (creating part o).model.sound = o.model.sound :=
  rfl

/-- Adding a part always changes the project. -/
theorem Project.withImported_ne (p : Project) (id : Nat) (name : String)
    : p.withImported id name ≠ p := by
  intro h
  have hlength := congrArg (fun q => q.parts.length) h
  simp [Project.withImported] at hlength

theorem Project.withCopy_ne (p : Project) (newId : Nat) (original : Part)
    : p.withCopy newId original ≠ p := by
  intro h
  have hlength := congrArg (fun q => q.parts.length) h
  simp [Project.withCopy] at hlength

theorem announced_keeps_saved (s : Session) (a : Action) (h : (perform s a).announced ≠ [])
    : (perform s a).model.savedRevision = s.savedRevision := by
  cases a
  all_goals
    simp only [perform, Session.importPart, Session.movePart, Session.duplicatePart,
        Session.removePart, Session.undo, Session.redo, Session.jumpTo, Session.markSaved, commit,
        creating, nothingHappens, refuse]
      at h ⊢
  all_goals repeat' split
  all_goals simp_all

/-! ## The laws -/

/-- No action can turn a sound session into a broken one. -/
theorem stays_sound (s : Session) (a : Action) (h : s.sound) : (perform s a).model.sound := by
  have hs := h
  rw [Session.sound_iff] at h
  obtain ⟨hle, hmax, hchain, hcurrent, hsaved⟩ := h
  cases a with
  | importPart name =>
    simp only [perform, Session.importPart, creating_sound]
    exact commit_sound _ _ _ hs
  | movePart part x y z =>
    simp only [perform, Session.movePart]
    repeat' split
    all_goals first | exact hs | exact commit_sound _ _ _ hs
  | duplicatePart part =>
    simp only [perform, Session.duplicatePart]
    repeat' split
    all_goals first | exact hs | (simp only [creating_sound]; exact commit_sound _ _ _ hs)
  | removePart part =>
    simp only [perform, Session.removePart]
    repeat' split
    all_goals first | exact hs | exact commit_sound _ _ _ hs
  | undo =>
    simp only [perform, Session.undo]
    split
    · exact hs
    · split
      · exact hs
      · next edit hedit =>
          split
          · exact hs
          · rw [Session.sound_iff]
            refine ⟨by simp; omega, hmax, hchain, ?_, by simp; omega⟩
            exact s.projectAt_before hchain hedit
  | redo =>
    simp only [perform, Session.redo]
    split
    · exact hs
    · next edit hedit =>
        split
        · exact hs
        · have hinside := (List.getElem?_eq_some_iff.mp hedit).1
          rw [Session.sound_iff]
          refine ⟨by simp; omega, hmax, hchain, ?_, by simp; omega⟩
          simp [Session.projectAt_eq, hedit]
  | jumpTo position =>
    simp only [perform, Session.jumpTo]
    split
    · exact hs
    · next label target hstate =>
        split
        · exact hs
        · split
          · exact hs
          · have htarget : s.projectAt position = some target := by simp [Session.projectAt, hstate]
            have hinside : position ≤ s.edits.length := by
              by_cases hzero : position = 0
              · omega
              · have hat := htarget
                rw [s.projectAt_eq] at hat
                simp [hzero] at hat
                obtain ⟨edit, hedit, _⟩ := hat
                have := (List.getElem?_eq_some_iff.mp hedit).1
                omega
            rw [Session.sound_iff]
            exact ⟨hinside, hmax, hchain, htarget, by simp; omega⟩
  | markSaved =>
    simp only [perform, Session.markSaved]
    rw [Session.sound_iff]
    exact ⟨hle, hmax, hchain, hcurrent, Nat.le_refl _⟩

/--
Whatever is done to a new session, and however much of it, the session
stays sound. This holds at every step of every scenario.
-/
theorem always_sound (actions : List Action) : (after Session.blank actions).sound :=
  Reglur.always
    (holds := fun (session : Session) => session.sound = true)
    (by decide) stays_sound actions

/-- A refused action changes nothing at all. -/
theorem refused_changes_nothing
    (s : Session) (a : Action) (reason : String) (h : (perform s a).returned = .refused reason)
    : (perform s a).model = s := by
  cases a
  all_goals
    simp only [perform, Session.importPart, Session.movePart, Session.duplicatePart,
        Session.removePart, Session.undo, Session.redo, Session.jumpTo, Session.markSaved, commit,
        creating, nothingHappens, refuse]
      at h ⊢
  all_goals repeat' split
  all_goals simp_all

/-- Apart from saving, an action that announces nothing changes nothing. -/
theorem silent_means_unchanged
    (s : Session) (a : Action) (hnotSave : a ≠ .markSaved) (h : (perform s a).announced = [])
    : (perform s a).model = s := by
  cases a
  all_goals
    simp only [perform, Session.importPart, Session.movePart, Session.duplicatePart,
        Session.removePart, Session.undo, Session.redo, Session.jumpTo, Session.markSaved, commit,
        creating, nothingHappens, refuse]
      at h ⊢
  all_goals repeat' split
  all_goals simp_all [Project.withImported_ne, Project.withCopy_ne]

/-- Anything announced is exactly one change, however big. -/
theorem announced_means_one_revision (s : Session) (a : Action) (h : (perform s a).announced ≠ [])
    : (perform s a).model.revision = s.revision + 1 := by
  cases a
  all_goals
    simp only [perform, Session.importPart, Session.movePart, Session.duplicatePart,
        Session.removePart, Session.undo, Session.redo, Session.jumpTo, Session.markSaved, commit,
        creating, nothingHappens, refuse]
      at h ⊢
  all_goals repeat' split
  all_goals simp_all

/-- Every announced change leaves the project with unsaved changes. -/
theorem change_means_unsaved
    (s : Session) (a : Action) (h : s.sound) (hannounced : (perform s a).announced ≠ [])
    : (perform s a).model.unsaved := by
  rw [Session.sound_iff] at h
  have hrevision := announced_means_one_revision s a hannounced
  have hsaved := announced_keeps_saved s a hannounced
  simp [Session.unsaved, hrevision, hsaved]
  omega

/-- Right after saving, there are no unsaved changes. -/
theorem saving_clears_unsaved (s : Session) : (Session.markSaved s).model.unsaved = false := by
  simp [Session.markSaved, Session.unsaved]

/-- A sound session never refuses undo or redo. -/
theorem undo_and_redo_never_refuse (s : Session) (h : s.sound)
    : (Session.undo s).returned = .ok ∧ (Session.redo s).returned = .ok := by
  rw [Session.sound_iff] at h
  obtain ⟨hle, hmax, hchain, hcurrent, hsaved⟩ := h
  constructor
  · simp only [Session.undo]
    split
    · rfl
    · next hne =>
        rw [s.projectAt_eq] at hcurrent
        simp [hne] at hcurrent
        obtain ⟨edit, hedit, hafter⟩ := hcurrent
        simp [hedit, hafter]
  · simp only [Session.redo]
    split
    · rfl
    · next edit hedit =>
        have hbefore := s.projectAt_before hchain hedit
        rw [hcurrent] at hbefore
        simp at hbefore
        simp [hbefore]

/-- Undo then redo puts everything back. Only the revision counter moves on. -/
theorem undo_then_redo (s : Session) (h : s.sound) (hasUndo : s.canUndo)
    : (Session.redo (Session.undo s).model).model = { s with revision := s.revision + 2 } := by
  rw [Session.sound_iff] at h
  obtain ⟨hle, hmax, hchain, hcurrent, hsaved⟩ := h
  have hpos : 0 < s.position := by simpa [Session.canUndo] using hasUndo
  have hne : s.position ≠ 0 := by omega
  rw [s.projectAt_eq] at hcurrent
  simp [hne] at hcurrent
  obtain ⟨edit, hedit, hafter⟩ := hcurrent
  have hback : s.position - 1 + 1 = s.position := by omega
  simp [Session.undo, Session.redo, hne, hedit, hafter, hback]

/-- Redo then undo puts everything back as well. -/
theorem redo_then_undo (s : Session) (h : s.sound) (hasRedo : s.canRedo)
    : (Session.undo (Session.redo s).model).model = { s with revision := s.revision + 2 } := by
  rw [Session.sound_iff] at h
  obtain ⟨hle, hmax, hchain, hcurrent, hsaved⟩ := h
  have hlt : s.position < s.edits.length := by simpa [Session.canRedo] using hasRedo
  obtain ⟨edit, hedit⟩ : ∃ edit, s.edits[s.position]? = some edit :=
    ⟨s.edits[s.position], by simp [hlt]⟩
  have hbefore := s.projectAt_before hchain hedit
  rw [hcurrent] at hbefore
  simp at hbefore
  simp [Session.undo, Session.redo, hedit, hbefore]

/-- Undo, redo and jumping never add or remove edits. -/
theorem moving_keeps_edits (s : Session)
    : (Session.undo s).model.edits = s.edits ∧ (Session.redo s).model.edits = s.edits
      ∧ ∀ position, (Session.jumpTo s position).model.edits = s.edits := by
  refine ⟨?_, ?_, fun position => ?_⟩
  all_goals simp only [Session.undo, Session.redo, Session.jumpTo, nothingHappens, refuse]
  all_goals repeat' split
  all_goals simp_all

/-- After any new edit there is nothing to redo. -/
theorem new_edit_clears_redo
    (s : Session) (a : Action) (label : String) (discardedRedo : Nat) (historyRestarted : Bool)
    (h : (perform s a).announced = [.committed label discardedRedo historyRestarted])
    : (perform s a).model.canRedo = false := by
  cases a
  all_goals
    simp only [perform, Session.importPart, Session.movePart, Session.duplicatePart,
        Session.removePart, Session.undo, Session.redo, Session.jumpTo, Session.markSaved, commit,
        creating, nothingHappens, refuse]
      at h ⊢
  all_goals revert h
  all_goals repeat' split
  all_goals simp_all [Session.canRedo]

end EditHistory
