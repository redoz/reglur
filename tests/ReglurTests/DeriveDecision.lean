import Reglur.Sugar.DeriveDecision
import ReglurTests.Fixtures

namespace ReglurTests.DeriveDecision

open Fixtures

example : (payment.determine ⟨⟨30⟩, 100⟩).after.balance = 70 := rfl
example : (payment.determine ⟨⟨100⟩, 100⟩).returned = .paid := rfl
example : (payment.determine ⟨⟨150⟩, 100⟩).after.balance = 100 := rfl

def reversed := rules_for% [payWithdrawal, refuseOverdraft]
def reversedPayment : Reglur.Decision reversed := by derive_decision

example (w : Withdrawal) : reversedPayment.determine w = payment.determine w := by
  apply payment.unique
  simpa [Reglur.Rules.permits, withdrawals, reversed, and_comm] using reversedPayment.sound w

@[rule "Refuse an overdraft"]
def refuse (request : Withdrawal) (effect : Effect) : Prop :=
  request.amount > request.balance → effect.returned = .insufficientFunds

def partialPayment := rules_for% [refuse, payWithdrawal]

#guard (partialPayment.diagnose ⟨⟨150⟩, 100⟩
  [⟨.insufficientFunds, ⟨99⟩⟩, ⟨.insufficientFunds, ⟨100⟩⟩]).startsWith "Ambiguous"

#fails_with "could not determine `balance`"
  def incompletePayment : Reglur.Decision partialPayment := by derive_decision
#end

@[rule "Only pay affordable amounts"]
def affordable (request : Withdrawal) (effect : Effect) : Prop :=
  effect.returned = .paid → request.amount ≤ request.balance

def guarded := rules_for% [affordable, refuseOverdraft, payWithdrawal]

#fails_with "a guard depends on the candidate"
  def conditional : Reglur.Decision guarded := by derive_decision
#end

@[rule "Return the input"]
def echo (n answer : Nat) : Prop := n = answer

def echoes := rules_for% [echo]
def echoed : Reglur.Decision echoes := by derive_decision

example (n : Nat) : echoed.determine n = n := rfl

@[rule "Return zero when the flag is set"]
def set (flag : Bool) (n : Nat) : Prop := flag = true → n = 0

@[rule "Return one when the flag is clear"]
def clear (flag : Bool) (n : Nat) : Prop := flag = false → n = 1

def flags := rules_for% [clear, set]
def flagged : Reglur.Decision flags := by derive_decision

example : flagged.determine true = 0 := rfl
example : flagged.determine false = 1 := rfl

structure Result where
  returned : Option Nat
  after : Nat
  announced : List Nat

@[rule "Report the new count when the request succeeds"]
def notices (_ : Nat) (r : Result) : Prop :=
  r.announced = if r.returned.isSome then [r.after] else []

@[rule "Increase a positive count, preserving zero"]
def count (n : Nat) (r : Result) : Prop :=
  r.after
      = (match r.returned with
        | some k => k + 1
        | none => n)
    ∧ r.returned = if n = 0 then none else some n

def changes := rules_for% [notices, count]
def reordered := rules_for% [count, notices]
def change : Reglur.Decision changes := by derive_decision
def sameChange : Reglur.Decision reordered := by derive_decision

example (n : Nat) : change.determine n = sameChange.determine n := rfl
example : change.determine 0 = ⟨none, 0, []⟩ := rfl
example : change.determine 2 = ⟨some 2, 3, [3]⟩ := rfl

def missingNotice := rules_for% [count]

#fails_with "announced"
  def incomplete : Reglur.Decision missingNotice := by derive_decision
#end

@[rule "Never announce anything"]
def silent (_ : Nat) (r : Result) : Prop := r.announced = []

def incompatible := rules_for% [notices, count, silent]

#fails_with "could not prove that the inferred answer satisfies every rule"
  def conflict : Reglur.Decision incompatible := by derive_decision
#end

end ReglurTests.DeriveDecision
