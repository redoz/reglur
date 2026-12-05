/-!
# What an action does
-/

namespace Reglur

/-- The result of one action. These are the three things checked after every
step: what the action handed back, what it announced, and the model it left.

Each rulebook chooses its own types for the three. -/
structure Outcome (Model Returned Announced : Type) where
  returned  : Returned          -- what it hands back
  announced : List Announced    -- what it announces, in order; `[]` means nothing
  model     : Model             -- the model it leaves behind
deriving Repr, DecidableEq

/-- For rulebooks whose actions never announce anything: a type with no values,
to use as `Announced`. -/
inductive Silent : Type
deriving Repr, DecidableEq

/-- Carry out several actions in a row and return the model that leaves. -/
def after {Model Action Returned Announced : Type}
    (perform : Model → Action → Outcome Model Returned Announced)
    (model : Model) (actions : List Action) : Model :=
  actions.foldl (fun model action => (perform model action).model) model

/-- If something holds of a model, and no action can make it stop holding,
then it holds after any actions at all.

This is what turns a law about one action into a law about every scenario.
The actions can be any list, so it covers every step of every script: the ones
written by hand, the random ones, and the ones nobody has written yet. -/
theorem always {Model Action Returned Announced : Type}
    {perform : Model → Action → Outcome Model Returned Announced} {holds : Model → Prop}
    {start : Model} (atStart : holds start)
    (kept : ∀ model action, holds model → holds (perform model action).model)
    (actions : List Action) : holds (after perform start actions) := by
  induction actions generalizing start with
  | nil => exact atStart
  | cons action rest stillHolds => exact stillHolds (kept start action atStart)

end Reglur
