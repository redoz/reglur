import Fixtures.Board
import ReglurSpec.Language

namespace ReglurSpec.Execution.Concurrency
open Lean Observations

structure Completion where
  position : Nat
  response : String
  announcements : List String
  deriving DecidableEq

/-- Number requests from zero in written order. Execute one permutation of those positions sequentially, passing each resulting model to the next action. Use the same order to explain every part of the report. Record one script only if all orders meet every expectation and yield identical steps, including the thorough flags. -/
@[rule "Use each position once. Return responses in request order, announcements in execution order and observations from the final model."]
def groupPrediction (execution : List Completion × List Observation) (prediction : Prediction) : Prop :=
  let order := execution.1
  order.length ≥ 2 ∧ (order.map (·.position)).Perm (List.range order.length) ∧
    prediction.responses.length = order.length ∧
    (∀ item ∈ order, prediction.responses[item.position]? = some item.response) ∧
    prediction.announcements = order.flatMap (·.announcements) ∧
    prediction.observations = execution.2

structure BoardEvidence where
  notices : Option (List Nat)
  display : Option Nat
  laterReads : List Nat

@[rule "On the shared board, keep both possible last writers until a report distinguishes them"]
def lastWriters (evidence : BoardEvidence) (remaining : List Nat) : Prop :=
  remaining.Nodup ∧ ∀ digit : Nat, digit ∈ remaining ↔
    (digit = 4 ∨ digit = 7) ∧
    (∀ sequence ∈ evidence.notices.toList, sequence = if digit = 4 then [7,4] else [4,7]) ∧
    (∀ shown ∈ evidence.display.toList, shown = digit) ∧
    (∀ value ∈ evidence.laterReads, value = digit)

run_meta do
  addDocStringCore ``lastWriters ("Write 4 and 7 together. Both orders return [4,7]. With no announcements reported and the slow screen omitted, either digit can remain. Announcements [7,4] require 4. A later read of 7 then contradicts that order. Without announcements, two reads of 7 agree but reads of 7 then 4 cannot both be right. Expand for the complete source.\n\n```lean\n" ++
    (include_str "../Fixtures/Board.lean").trimAscii.toString ++ "\n```")

@[evidence "A read cannot change which digit the preceding group left on the board"]
theorem stable (e : BoardEvidence) (remaining : List Nat)
    (valid : lastWriters e remaining) (digit : Nat) :
    lastWriters {e with laterReads := digit :: e.laterReads} (remaining.filter (· == digit)) := by
  refine ⟨valid.1.filter _, ?_⟩
  intro d
  simp only [List.mem_filter, valid.2 d, beq_iff_eq, List.mem_cons, forall_eq_or_imp]
  grind

def candidates (e : BoardEvidence) : List Nat :=
  [4,7].filter fun d =>
    e.notices.all (· == (if d == 4 then [7,4] else [4,7])) &&
    e.display.all (· == d) && e.laterReads.all (· == d)

@[evidence "For any reports, filtering the two possible last writers gives exactly the permitted digits"]
theorem exact (e : BoardEvidence) : lastWriters e (candidates e) := by
  refine ⟨(by decide : ([4,7] : List Nat).Nodup).filter _, ?_⟩
  intro d
  obtain ⟨notices,display,reads⟩ := e
  cases notices <;> cases display <;>
    simp [candidates, Option.all, List.all_eq_true] <;> grind

private def writeOrder (reverse : Bool) : List Completion :=
  let writes := [Completion.mk 0 "4" ["4"], Completion.mk 1 "7" ["7"]]
  if reverse then writes.reverse else writes

-- Check both orders using the generated action dispatcher. The prediction
-- must not move returned values along with their announcements.
#guard [false,true].all fun reverse =>
  let order := writeOrder reverse
  let step : Reglur.Step Board.Action := ⟨[.write 4,.write 7],true⟩
  let (_,responses,notices,model) := Board.rulebook.foresee
    {model := Board.rulebook.start, names := []} step (order.map (·.position))
  let view := [Observation.mk "board" (toString model.digit)]
  let prediction : Prediction := ⟨(responses.getArr?.toOption.getD #[]).toList.map Json.compress,
    (notices.getArr?.toOption.getD #[]).toList.map Json.compress, view⟩
  let expected := (order,[Observation.mk "board" (if reverse then "4" else "7")])
  letI : Decidable (groupPrediction expected prediction) := by
    unfold groupPrediction; infer_instance
  decide (groupPrediction expected prediction)

end ReglurSpec.Execution.Concurrency
