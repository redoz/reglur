import Lean.Elab.Deriving.FromToJson

/-!
# Scripts

A script is what the runner replays against the system under test (SUT): a
named list of steps, carried out one after another from a fresh start. A step
is usually one action. It can be several, taken at the same moment.

Authors do not write scripts. They write scenarios (see `Scenario.lean`), and
each scenario leaves a script behind.
-/

namespace Reglur

structure Step (Action : Type) where
  /-- One action, or several that are sent to the SUT at the same moment. -/
  actions : List Action
  /--
  Also consult the slow observers at this step, such as one that saves and
  reloads. Switched off only where it would make a long scenario too slow.
  -/
  thorough : Bool
deriving Repr, BEq, Lean.ToJson, Lean.FromJson

/-- A step of one action. -/
def Step.one {Action : Type} (action : Action) (thorough : Bool) : Step Action := {
  actions := [action]
  thorough
}

def Step.isTogether {Action : Type} (step : Step Action) : Bool :=
  match step.actions with
  | _ :: _ :: _ => true
  | _ => false

structure Script (Action : Type) where
  name : String
  steps : List (Step Action)
deriving Repr, Lean.ToJson, Lean.FromJson

end Reglur
