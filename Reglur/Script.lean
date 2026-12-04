/-!
# Scripts

A script is what the runner replays against the system under test (SUT): a
named list of actions, carried out one after another on a freshly started SUT.

Authors do not write scripts. They write scenarios (see `Scenario.lean`), and
each scenario leaves a script behind.
-/

namespace Reglur

structure Step (Action : Type) where
  action : Action
  /-- Also consult the slow observers at this step, such as one that saves and
  reloads. Switched off only where it would make a long scenario too slow. -/
  thorough : Bool
deriving Repr

structure Script (Action : Type) where
  name  : String
  steps : List (Step Action)
deriving Repr

end Reglur
