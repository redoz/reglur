import Reglur

namespace Mill
open Reglur.Scenario

structure Model where
  grain : Nat := 8
deriving DecidableEq

@[action "grind {sacks} sacks"]
def Model.grind (m : Model) (sacks : Nat) : Reglur.Outcome Model Nat String :=
  let taken := min sacks m.grain
  ⟨taken, ["ground"], ⟨m.grain - taken⟩⟩

@[action]
def Model.weigh (m : Model) : Reglur.Outcome Model Nat String :=
  ⟨m.grain, [], m⟩

declare_actions

structure Reading where
  grain : Nat
deriving Lean.FromJson

@[observer]
def scale : Reglur.Observer Model Reading where
  name := "scale"
  sees m := ⟨m.grain⟩

@[scenario "Weigh the grain"]
def grinding : Scenario Unit := do
  expect (← see scale).grain = 8
  let taken ← grind 3
  expect taken = 3
  expect (← returned) = taken
  expect (← announced) = ["ground"]
  expect (← see scale).grain + taken = 8
  weigh
  expect (← returned) = 5
  expect (← announced) = []

@[scenario "Weigh the grain"]
def repeated : Scenario Unit := do
  times 0 (grind 8)
  quickly do
    grind 1
    quickly (grind 2)
    weigh
  times 2 (grind 1)
  expect (← see scale).grain = 3

abbrev Story := Scenario Unit

@[scenario ""]
def opening : Story := do
  expect (← see scale).grain = 8

@[scenario "   "]
def inspection : Scenario Unit := weigh

end Mill
