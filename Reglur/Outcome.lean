/-!
# What an action does
-/

namespace Reglur

/-- The result of one action. These are the three things checked after every
step: what the action handed back, what it announced, and the world it left.

Each rulebook chooses its own types for the three. -/
structure Outcome (World Returned Announced : Type) where
  returned  : Returned          -- what it hands back
  announced : List Announced    -- what it announces, in order; `[]` means nothing
  world     : World             -- the world it leaves behind
deriving Repr, DecidableEq

/-- For rulebooks whose actions never announce anything: a type with no values,
to use as `Announced`. -/
inductive Silent : Type
deriving Repr, DecidableEq

/-- Carry out several actions in a row and return the world that leaves. -/
def after {World Action Returned Announced : Type}
    (perform : World → Action → Outcome World Returned Announced)
    (world : World) (actions : List Action) : World :=
  actions.foldl (fun world action => (perform world action).world) world

/-- If something holds of a world, and no action can make it stop holding,
then it holds after any actions at all.

This is what turns a law about one action into a law about every scenario.
The actions can be any list, so it covers every step of every script: the ones
written by hand, the random ones, and the ones nobody has written yet. -/
theorem always {World Action Returned Announced : Type}
    {perform : World → Action → Outcome World Returned Announced} {holds : World → Prop}
    {start : World} (atStart : holds start)
    (kept : ∀ world action, holds world → holds (perform world action).world)
    (actions : List Action) : holds (after perform start actions) := by
  induction actions generalizing start with
  | nil => exact atStart
  | cons action rest stillHolds => exact stillHolds (kept start action atStart)

end Reglur
