import Reglur

namespace Beacon
open Reglur.Scenario

inductive Colour where
  | red | green
deriving Repr, DecidableEq, Lean.ToJson

structure Model where
  lamp : Colour := .red
deriving DecidableEq

@[fixture] def Model.reset (_ : Model) : Reglur.Outcome Model Colour Colour :=
  ⟨.red, [], {}⟩

@[action] def Model.light (_ : Model) (colour : Colour) : Reglur.Outcome Model Colour Colour :=
  ⟨colour, [colour], ⟨colour⟩⟩

@[action] def Model.inspect (m : Model) : Reglur.Outcome Model Colour Colour :=
  ⟨m.lamp, [], m⟩

declare_actions

structure Panel where
  lamp : Colour

@[observer] def panel : Reglur.Observer Model Panel where
  name := "panel"
  sees m := ⟨m.lamp⟩

def sample : Scenario Colour := quickly (inspect : Scenario Colour)

def race : Scenario Unit := together do
  light .green
  light .red

@[scenario "Switch the lamp"]
def switchLamp : Scenario Unit := do
  let initial ← sample
  expect initial = .red
  expect (← announced) = []
  times 2 (light .green : Scenario Colour)
  expect (← returned) = .green
  expect (← announced) = [.green]

@[scenario "Inspect after competing signals"]
def signals : Scenario Unit := do
  reset
  quickly race
  let colour ← inspect
  expect (← see panel).lamp = colour

declare_rulebook "Beacon"
end Beacon
