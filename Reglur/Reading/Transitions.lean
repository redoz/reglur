import Reglur.Reading.Model

/-!
Connect a lifecycle edge to the rules that decide and apply the change.
Declaration identities do the matching; printed labels are never keys.
-/
namespace Reglur.Reading

open Lean

structure TransitionOutcome where
  condition : String
  response : String
  accepted : Bool
deriving ToJson

structure TransitionEvidence where
  decision : Name
  effect : Name
  outcomes : List TransitionOutcome
deriving ToJson

private def matchingOutcomes
    (rows : List Decision) (update : StateUpdate) (current requested : Name) (accepted : List Name)
    : List TransitionOutcome :=
  rows.filterMap fun row => do
    let c ← row.stateCase
    guard (c.update == update && c.current == current && c.requested == requested)
    return ⟨c.condition, row.response, accepted.contains c.answer⟩

/--
Preserve the order of refusals and successes. A refusal alone cannot
explain how an entity reaches the requested state.
-/
def edgeEvidence (rules : Array (Name × Clause)) (field current requested : Name)
    : List TransitionEvidence := Id.run do
  let mut explanations := []
  for (effectRule, effect) in rules do
    let some meaning := effect.meaning
      | continue
    let some change := meaning.update
      | continue
    unless change.field == field && !meaning.accepted.isEmpty do
      continue
    for (responseRule, decision) in rules do
      let outcomes := matchingOutcomes decision.decisions change current requested meaning.accepted
      if outcomes.any (·.accepted) then
        explanations := ⟨responseRule, effectRule, outcomes⟩ :: explanations
  return explanations.reverse

structure TransitionLabel where
  caption : String := ""
  condition : String := ""
deriving Inhabited

/--
A guard can stand alone on the arrow only if no earlier case takes
priority and no later case can also accept the request.
-/
def transitionLabel (evidence : List TransitionEvidence) : TransitionLabel := Id.run do
  let [reason] := evidence
    | return {}
  let [change] := reason.outcomes.filter (·.accepted)
    | return {}
  let first := reason.outcomes.head?.any (·.accepted)
  let condition := if first && reason.outcomes.length > 1 then change.condition else ""
  return ⟨(change.response.replace "“" "").replace "”" "", condition⟩

end Reglur.Reading
