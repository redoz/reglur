import Reglur

namespace Counter
open Reglur.Scenario

structure Model where
  value : Nat := 0
deriving DecidableEq

@[fixture]
def Model.reset (_ : Model) (value : Nat) : Reglur.Outcome Model Nat String :=
  ⟨value, [], ⟨value⟩⟩

@[action "add {amount}"]
def Model.add (m : Model) (amount : Nat) : Reglur.Outcome Model Nat String :=
  ⟨m.value + amount, [], ⟨m.value + amount⟩⟩

declare_actions

structure Reading where
  total : Nat

@[observer]
def display : Reglur.Observer Model Reading where
  name := "count"
  slow := true
  sees m := ⟨m.value⟩

@[scenario "Resume counting"]
def resume : Scenario Unit := do
  reset 8
  add 3

@[scenario "Count on two lines"]
def both : Scenario Unit := do
  together do
    add 1
    add 3
  add 2

@[scenario "Count without reading"]
def quick : Scenario Unit := do
  quickly (add 3)
  add 1

@[scenario "Resume on both lines"]
def resumed : Scenario Unit := do
  reset 4
  together do
    add 1
    add 2

declare_rulebook "Counter"
end Counter
