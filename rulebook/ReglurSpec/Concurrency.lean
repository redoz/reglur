import Courses
import ReglurSpec.Language

namespace ReglurSpec.Execution.Concurrency
open Lean Observations

structure Completion where
  position : Nat
  response : String
  announcements : List String
deriving DecidableEq

/--
Number requests from zero in written order. Choose one permutation of the request positions. Execute the actions one at a time in that order. Pass the resulting model to the next action. Use the same order to explain the entire report.

Every order must meet every expectation. All orders must produce identical steps, including the thorough flags. Only then can Reglur record a single script.
-/
@[rule "Each request position must occur once. Expected responses must follow request order. Announcements must follow execution order. Observations must come from the final model."]
def groupOutcome (execution : List Completion × List Observation) (outcome : ExpectedOutcome)
    : Prop :=
  let order := execution.1
  order.length ≥ 2 ∧ (order.map (·.position)).Perm (List.range order.length)
    ∧ outcome.responses.length = order.length
    ∧ (∀ item ∈ order, outcome.responses[item.position]? = some item.response)
    ∧ outcome.announcements = order.flatMap (·.announcements) ∧ outcome.observations = execution.2

structure ReminderEvidence where
  notices : Option (List Nat)
  display : Option Nat
  laterReads : List Nat

/--
Two administrators choose delays of four and seven days. The responses
follow request order. The announcements follow execution order. With no
announcements or invitation history, either setting can survive. An announcement
sequence of seven then four requires a four-day delay. Two later reads of
seven and four contradict both orders.
-/
@[rule "Until a report distinguishes the two possible reminder delays, Reglur must retain both."]
def lastWriters (evidence : ReminderEvidence) (remaining : List Nat) : Prop :=
  remaining.Nodup
    ∧ ∀ digit : Nat,
      digit ∈ remaining
        ↔ (digit = 4 ∨ digit = 7)
          ∧ (∀ sequence ∈ evidence.notices.toList, sequence = if digit = 4 then [7, 4] else [4, 7])
          ∧ (∀ shown ∈ evidence.display.toList, shown = digit)
          ∧ (∀ value ∈ evidence.laterReads, value = digit)

@[evidence "A read cannot change the delay set by the preceding group."]
theorem stable
    (e : ReminderEvidence) (remaining : List Nat) (valid : lastWriters e remaining) (digit : Nat)
    : lastWriters { e with laterReads := digit :: e.laterReads }
      (remaining.filter (· == digit)) := by
  refine ⟨valid.1.filter _, ?_⟩
  intro d
  simp only [List.mem_filter, valid.2 d, beq_iff_eq, List.mem_cons, forall_eq_or_imp]
  grind

def candidates (e : ReminderEvidence) : List Nat :=
  [4, 7].filter fun d =>
    e.notices.all (· == (if d == 4 then [7, 4] else [4, 7])) && e.display.all (· == d)
      && e.laterReads.all (· == d)

@[evidence "Filtering the two possible last writers gives exactly the permitted delays."]
theorem exact (e : ReminderEvidence) : lastWriters e (candidates e) := by
  refine ⟨(by decide : ([4, 7] : List Nat).Nodup).filter _, ?_⟩
  intro d
  obtain ⟨notices, display, reads⟩ := e
  cases notices <;> cases display <;> simp [candidates, Option.all, List.all_eq_true]
  grind

private def writeOrder (reverse : Bool) : List Completion :=
  let write := fun i n =>
    Completion.mk i (toJson (Courses.Response.reminder n)).compress
      [(toJson (Courses.Notice.reminderChanged n)).compress]
  let writes := [write 0 4, write 1 7]
  if reverse then writes.reverse else writes

-- Check both orders using the generated action dispatcher. The model
-- must not move returned values along with their announcements.
#guard [false, true].all fun reverse =>
  let order := writeOrder reverse
  let step : Reglur.Step Courses.Action := ⟨[.setReminder 4, .setReminder 7], true⟩
  let (_, responses, notices, model) :=
    Courses.rulebook.foresee { model := Courses.rulebook.start, names := [] } step
      (order.map (·.position))
  let view := [Observation.mk "delay" (toString (Courses.invitations.sees model).reminderDays)]
  let outcome : ExpectedOutcome := ⟨
    (responses.getArr?.toOption.getD #[]).toList.map Json.compress,
    (notices.getArr?.toOption.getD #[]).toList.map Json.compress,
    view
  ⟩
  let expected := (order, [Observation.mk "delay" (if reverse then "4" else "7")])
  letI : Decidable (groupOutcome expected outcome) := by unfold groupOutcome; infer_instance
  decide (groupOutcome expected outcome)

end ReglurSpec.Execution.Concurrency
