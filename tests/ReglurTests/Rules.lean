import Reglur
import ReglurTests.Support

namespace ReglurTests.Rules

structure Change where
  before : Nat
  amount : Nat

@[rule "All of the amount is credited"]
def credit (change : Change) (after : Nat) : Prop := after = change.before + change.amount

@[rule "The balance cannot fall"]
def neverLess (change : Change) (after : Nat) : Prop := change.before ≤ after

def deposit := rules_for% [credit, neverLess]
example : deposit.resolve ⟨10, 5⟩ [10, 15, 15] = .unique 15 := by decide

def observed (seen : Reglur.Seen) : Except String (Option (Change × Nat)) := do
  let some amount := seen.action
    | return none
  return some (⟨10, ← Lean.fromJson? amount⟩, ← Lean.fromJson? seen.returned)

def results (amount : Option Lean.Json) : Except String (List (Option Bool)) :=
  (deposit.laws observed).mapM fun law =>
    law.check {
      action := amount
      returned := Lean.toJson 12
      announced := .null
      before := []
      after := []
    }

#guard (results (some (Lean.toJson 5))).toOption == some [some false, some true]
#guard (results none).toOption == some [none, none]
#guard !(results (some .null)).isOk

#fails_with "same input and answer types"
  @[rule "Wrong operation"]
  def wrong (_ : Nat) (after : Nat) : Prop := after = 0
  def invalid := rules_for% [credit, wrong]
#end

#fails_with "return Prop"
  @[rule "A calculation"]
  def calculation (x y : Nat) := x + y
#end

#fails_with "already in this decision"
  def repeated := rules_for% [credit, credit]
#end

end ReglurTests.Rules
