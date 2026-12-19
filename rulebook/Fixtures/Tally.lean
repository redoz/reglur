import Reglur

namespace Tally
open Reglur.Scenario

structure Model where
  total : Nat := 0
deriving DecidableEq

@[action "add {amount}"]
structure Add where
  amount : Nat

@[handler]
def increase (before : Model) (request : Add) : Reglur.Outcome Model Nat String :=
  let total := before.total + request.amount
  ⟨total, ["added"], ⟨total⟩⟩

declare_actions

structure Reading where
  total : Nat
deriving Lean.FromJson

@[observer]
def display : Reglur.Observer Model Reading where
  name := "display"
  sees model := ⟨model.total⟩

@[transition "The total never decreases"]
def monotone (before after : Reading) : Prop :=
  before.total ≤ after.total

@[scenario "Add twice", illustrates [monotone]]
def twice : Scenario Unit := do
  add 2
  let result ← add 3
  expect result = 5
  expect (← announced) = ["added"]
  expect (← see display).total = 5

declare_rulebook "Tally" where
  laws := laws_for% display [monotone]

#eval rulebook.check
end Tally
