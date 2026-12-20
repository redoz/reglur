import Reglur

namespace Signal
open Reglur.Scenario

structure Model where
  level : Nat := 0
deriving DecidableEq

inductive Reply where
  | changed (high : Bool)
  | reset
  | saturated
deriving DecidableEq, Repr

@[action]
def Model.raiseBy (m : Model) (amount : Nat) : Reglur.Outcome Model Reply Bool :=
  let next := min 7 (m.level + amount)
  if next = m.level then ⟨.saturated, [], m⟩
  else ⟨.changed (next ≥ 4), if next ≥ 4 then [next = 7] else [], ⟨next⟩⟩

@[action]
def Model.clear (_ : Model) : Reglur.Outcome Model Reply Bool :=
  ⟨.reset, [], {}⟩

declare_actions

structure Panel where
  active : Bool
  warning : Option Bool
  lights : List Bool

@[observer]
def panel : Reglur.Observer Model Panel where
  name := "signal panel"
  sees m := ⟨m.level > 0, if m.level ≥ 4 then some (m.level = 7) else none,
    if m.level = 0 then [] else [m.level ≥ 2]⟩

@[scenario "Start low"]
def startLow : Scenario Unit := raiseBy 1

def chooseStep (m : Model) : Reglur.Gen Action := do
  if m.level ≥ 4 && (← Reglur.Gen.chance 60) then return .clear
  return .raiseBy (1 + (← Reglur.Gen.below 3))

declare_rulebook "Signal" where
  pickAction := chooseStep
  randomScenarios := 3
  shortest := 2
  longest := 6
end Signal
