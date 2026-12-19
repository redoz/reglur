import Admission.Proofs

/-!
# What admission promises

`InEveryRun` means after any number of steps, starting from a fresh run.
-/

namespace Admission

def InEveryRun (claim : Model → Prop) : Prop :=
  ∀ steps, claim (Reglur.after perform Model.fresh steps)

@[invariant "those running may run together"]
def compatible (run : Loop) : Prop :=
  mayRunTogether run.running

theorem running_together :
    InEveryRun fun run => compatible (loop.sees run) :=
  fun steps => (always_sound steps).together

@[invariant "no more candidates run at once than the limit"]
def withinLimit (run : Loop) : Prop :=
  run.running.length ≤ run.limit

theorem within_limit :
    InEveryRun fun run => withinLimit (loop.sees run) :=
  fun steps => (always_sound steps).room

@[transition "a request to cancel or stop is never taken back"]
def requestsPersist (before after : Loop) : Prop :=
  (before.cancelRequested → after.cancelRequested) ∧
  (before.stopRequested → after.stopRequested)

def Model.endedNormally (run : Model) : Prop :=
  run.phase = .ended ∧ !run.stopped ∧ !run.cancelled

/-- If the run ends without a stop or cancellation, everyone has run. -/
theorem everyone_runs :
    InEveryRun fun run => run.endedNormally → run.line = [] := by
  intro steps ⟨ended, notStopped, notCancelled⟩
  simp at notStopped notCancelled
  exact (always_sound steps).everyoneRan ended notStopped notCancelled

/-- After admission, everyone still waiting either lacks a place or would
clash with someone running. For example, with one of two places free, a
candidate may still have to wait for the database. -/
theorem nobody_waits_who_fits (limit : Nat) (running line : List Candidate) :
    let admitted := letIn limit running line
    let nowRunning := running ++ admitted
    ∀ candidate ∈ line, candidate ∉ admitted →
      limit ≤ nowRunning.length ∨ ¬mayRunTogether (nowRunning ++ [candidate]) := by
  intro admitted nowRunning candidate inLine passedOver
  by_cases full : limit ≤ nowRunning.length
  · exact Or.inl full
  · right
    simpa [nowRunning, admitted] using
      nobody_held_back limit line running candidate inLine passedOver (Nat.lt_of_not_ge full)

end Admission
