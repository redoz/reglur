import Reglur.Decision

/-!
Use the same request and observations to pose a question to the model
and to check the answer reported by the system under test.
-/

namespace Reglur
open Lean

variable {Model View Request Input Action Returned Announced : Type}

/--
The main observer supplies the before and after views. Other observers
can contribute to the input without becoming part of the resulting state.
-/
structure Context (Model View Request Input : Type) where
  observer : Observer Model View
  prepare : Request → Model → Input
  read : Request → List (String × Json) → Except String Input

def Observer.context
    [FromJson View] (observer : Observer Model View) (input : Request → View → Input)
    : Context Model View Request Input where
  observer
  prepare request model := input request (observer.sees model)
  read request views := input request <$> observer.readView views

namespace Context

def reading
    {Extra : Type} [FromJson Extra]
    (context : Context Model View Request (Extra → Input)) (extra : Observer Model Extra)
    : Context Model View Request Input where
  observer := context.observer
  prepare request model := context.prepare request model (extra.sees model)
  read request views := do return (← context.read request views) (← extra.readView views)

variable (context : Context Model View Request Input)

/-- Put the view back in the larger model. Reading it back must recover the decision's view. -/
def perform
    {rules : Rules Input (Outcome View Returned Announced)} (decision : Decision rules)
    (model : Model) (request : Request)
    (update : View → Model)
    (_ : ∀ view, context.observer.sees (update view) = view := by
      first | intro; rfl | fail "prove that observing the updated model recovers the chosen view")
    : Outcome Model Returned Announced :=
  let answer := decision.determine (context.prepare request model)
  { answer with model := update answer.model }

theorem perform_sound
    {rules : Rules Input (Outcome View Returned Announced)} (decision : Decision rules)
    (model : Model) (request : Request)
    (update : View → Model) (reads : ∀ view, context.observer.sees (update view) = view)
    : let result := context.perform decision model request update reads
      rules.permits (context.prepare request model) {
          result with
          model := context.observer.sees result.model
        }
        = true := by
  simp only [perform, reads]
  exact decision.sound _

/-- When the full model is visible and announcements are impossible, an effect suffices. -/
def silent
    {rules : Rules Input (Effect Model Returned)}
    (context : Context Model Model Request Input)
    (decision : Decision rules)
    (_ : ∀ m, context.observer.sees m = m := by
      first
      | intro; rfl
      | fail "a silent effect needs an observer that returns the entire model unchanged")
    : Model → Request → Outcome Model Returned Silent := fun model request =>
  (decision.determine (context.prepare request model)).outcome

variable [FromJson Action] [FromJson View] [FromJson Returned]

private def selected (select : Action → Option Request) (action : Action) (seen : Seen)
    : Except String (Option Input) := do
  let some request := select action
    | return none
  return some (← context.read request seen.before)

def checks
    [FromJson Announced]
    (rules : Rules Input (Outcome View Returned Announced)) (select : Action → Option Request)
    : List Law :=
  rules.onSingle fun action seen => do
    let some input ← context.selected select action seen
      | return none
    return some (
      input,
      ⟨
        ← fromJson? seen.returned,
        ← fromJson? seen.announced,
        ← context.observer.readView seen.after
      ⟩
    )

def effects (rules : Rules Input (Effect View Returned)) (select : Action → Option Request)
    : List Law :=
  rules.onEffect context.observer (context.selected select)

end Context
end Reglur
