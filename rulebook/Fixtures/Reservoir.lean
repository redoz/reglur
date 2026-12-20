import Reglur

namespace Reservoir
open Reglur.Scenario

structure Model where
  litres : Nat := 5
deriving DecidableEq

@[fixture]
def Model.prime (_ : Model) (litres : Nat) : Reglur.Outcome Model Nat String :=
  ⟨litres, [], ⟨litres⟩⟩

@[action "add {litres} litres"]
def Model.pour (m : Model) (litres : Nat) : Reglur.Outcome Model Nat String :=
  let level := min 20 (m.litres + litres)
  ⟨level, ["filled"], ⟨level⟩⟩

declare_actions

structure Level where
  litres : Nat
deriving Lean.FromJson

@[observer]
def gauge : Reglur.Observer Model Level where
  name := "tank gauge"
  sees m := ⟨m.litres⟩

@[invariant "Stay within capacity"]
def capacity (v : Level) : Prop := v.litres ≤ 20

@[transition "Keep the water already stored"]
def stored (before after : Level) : Prop := before.litres ≤ after.litres

@[transition "Add no more than ten litres at a time"]
def rate (before after : Level) : Prop := after.litres ≤ before.litres + 10

@[scenario "Top up twice", illustrates [stored]]
def twice : Scenario Unit := do
  pour 2
  pour 3

@[scenario "Partly full tank", illustrates [rate]]
def partlyFull : Scenario Unit := do
  prime 17
  pour 1

@[scenario "Read after a quick pour"]
def gap : Scenario Unit := do
  pour 3
  quickly (pour 2)
  pour 1

@[scenario "Two inlets", illustrates [capacity]]
def inlets : Scenario Unit := do
  together do
    pour 1
    pour 2
  pour 3

def chooseStep (_ : Model) : Reglur.Gen Action := pure (.pour 4)

declare_rulebook "Reservoir" where
  laws := laws_for% gauge [capacity, stored, rate]
  pickAction := chooseStep
  randomScenarios := 2
  shortest := 1
  longest := 1
end Reservoir
