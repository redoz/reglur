import Reglur

namespace Tide
open Reglur.Scenario

structure Model where
  level : Nat := 0
deriving DecidableEq

@[action] def Model.raise (m : Model) (byAmount : Nat) : Reglur.Outcome Model Nat String :=
  ⟨m.level + byAmount, [], ⟨m.level + byAmount⟩⟩

declare_actions

def gauge : Reglur.Observer Model Nat where
  name := "level"
  sees m := m.level

def reading : Scenario Nat := quickly (raise 1 : Scenario Nat)

def checkLevel (level : Nat) : Scenario Unit := do
  expect (← see gauge) = level

@[scenario "Rising water"]
def rising : Scenario Unit := do
  times 2 reading
  checkLevel 2

end Tide
