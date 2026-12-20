import Reglur

namespace Scale

structure Model where
  grams : Nat := 0

structure Dial where
  grams : Nat
deriving Lean.FromJson, DecidableEq

@[rule "Return the weight placed on the scale"]
def exactWeight (load reading : Nat) : Prop := reading = load

@[invariant "The dial stays within range"]
def inRange (v : Dial) : Prop := v.grams ≤ 100

@[transition "Adding weight cannot lower the reading"]
def rises (before after : Dial) : Prop := before.grams ≤ after.grams

@[evidence "Adding weight within capacity"]
theorem addition (v : Dial) (n : Nat) (fits : v.grams + n ≤ 100) :
    let next : Dial := ⟨v.grams + n⟩
    inRange next ∧ (rises v next ∧ inRange next) :=
  ⟨fits, Nat.le_add_right _ _, fits⟩

def answers := rules_for% [exactWeight]

@[action] def Model.add (m : Model) (grams : Nat) : Reglur.Outcome Model Nat String :=
  ⟨grams, [], ⟨m.grams + grams⟩⟩

declare_actions

@[observer] def dial : Reglur.Observer Model Dial where
  name := "scale"
  sees m := ⟨m.grams⟩

@[scenario "Weigh ten grams", illustrates [exactWeight, rises]]
def weigh : Scenario Unit := do
  add 10

declare_rulebook "Scale" where
  laws := laws_for% dial [rises, inRange]
end Scale
