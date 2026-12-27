import Reglur
import ReglurTests.Support

namespace ReglurTests.Fixtures

structure Model where
  balance : Nat := 0
deriving Repr, DecidableEq, Lean.FromJson

inductive Returned where
  | ready
  | paid
  | insufficientFunds
deriving Repr, DecidableEq, Lean.FromJson

abbrev Outcome := Reglur.Outcome Model Returned Reglur.Silent

@[fixture "an account with {balance}"]
def Model.givenAccount (_ : Model) (balance : Nat) : Outcome := {
  model := { balance }
  returned := .ready
  announced := []
}

@[action "withdraw {amount}"]
structure Withdraw where
  amount : Nat

structure Withdrawal extends Withdraw where
  balance : Nat

abbrev Effect := Reglur.Effect Model Returned

@[rule "Refuse an overdraft without taking any money"]
def refuseOverdraft (request : Withdrawal) (effect : Effect) : Prop :=
  request.amount > request.balance
    → effect.returned = .insufficientFunds ∧ effect.after.balance = request.balance

@[rule "Pay an affordable withdrawal and deduct exactly the amount requested"]
def payWithdrawal (request : Withdrawal) (effect : Effect) : Prop :=
  request.amount ≤ request.balance
    → effect.returned = .paid ∧ effect.after.balance + request.amount = request.balance

def withdrawals := rules_for% [refuseOverdraft, payWithdrawal]

@[decision "The balance and requested amount determine the reply and the remaining balance."]
def payment : Reglur.Decision withdrawals := by derive_decision

@[observer]
def account : Reglur.Observer Model Model where
  name := "account"
  sees := id

def withdrawal := account.context fun request before => Withdrawal.mk request before.balance

@[handler]
def Model.pay := withdrawal.silent payment

declare_actions

deriving instance Lean.FromJson for Action

#guard (Action.input.withdraw (.withdraw 9)).map (·.amount) == some 9
#guard (Action.input.withdraw (.givenAccount 9)).isNone

@[transition "Withdrawals cannot increase the balance"]
def neverIncreases (before after : Model) : Prop :=
  requirement% before after "The balance must not increase."

theorem withdrawal_follows_rules (before : Model) (amount : Nat)
    : let outcome := perform before (.withdraw amount)
      withdrawals.permits (withdrawal.prepare ⟨amount⟩ before) ⟨outcome.returned, outcome.model⟩
        = true := by
  exact payment.sound (withdrawal.prepare ⟨amount⟩ before)

theorem withdrawal_exact (before : Model) (request : Withdraw) (out : Outcome)
    : withdrawals.permits (withdrawal.prepare request before) ⟨out.returned, out.model⟩ = true
      ↔ out = before.pay request :=
  payment.silentExact (withdrawal.prepare request before) out

def withdrawalChecks := withdrawal.effects withdrawals Action.input.withdraw

open Reglur.Scenario

@[evidence "An empty account has no more money than any starting balance"]
theorem emptyAccount (before : Model) : neverIncreases before ⟨0⟩ := Nat.zero_le _

@[scenario "A refused withdrawal leaves the money available", illustrates [refuseOverdraft]]
def refusal : Scenario Unit := do
  givenAccount (balance := 100)
  let result ← withdraw (amount := 150)
  expect result = .insufficientFunds
  expect (← see account).balance = 100
  let second ← withdraw (amount := 100)
  expect second = .paid

declare_rulebook "Withdrawals" where
  laws := withdrawalChecks ++ laws_for% account [neverIncreases]

#eval rulebook.check
#guard rulebook.rulesBreakLaws.isEmpty

-- A fee on refusal and a short debit both pass the weaker balance law.
-- The action rules must still catch them, independently of the model.
def observed (amount balance : Nat) (result : Returned) : Reglur.Seen := {
  action := some (Lean.toJson (Action.withdraw amount))
  returned := Lean.toJson result
  announced := .arr #[]
  before := [("account", Lean.toJson (Model.mk 100))]
  after := [("account", Lean.toJson (Model.mk balance))]
}

def verdicts (step : Reglur.Seen) := rulebook.laws.mapM fun law => law.check step

@[rule "A withdrawal of zero must succeed."]
def zeroWithdrawal (request : Withdraw) (effect : Effect) : Prop :=
  request.amount = 0 → effect.returned = .paid

#guard Id.run do
  let [law] := (rules_for% [zeroWithdrawal]).onRequest account Action.input.withdraw
    | return false
  let step := { observed 0 100 .paid with before := [] }
  return law.binding == .action && (law.check step).toOption == some (some true)
    && (law.check { step with returned := Lean.toJson Returned.insufficientFunds }).toOption
      == some (some false)
    && !(law.check { step with after := [] }).isOk
    && (law.check { step with action := none, after := [] }).toOption == some none

#guard (verdicts (observed 150 99 .insufficientFunds)).toOption
  == some [some false, some true, some true]
#guard (verdicts (observed 100 1 .paid)).toOption == some [some true, some false, some true]
#guard (verdicts { observed 100 0 .paid with action := none }).toOption
  == some [none, none, some true]
#guard !(verdicts { observed 100 0 .paid with returned := .null }).isOk

#guard rulebook.scripts.map (·.steps.length) == [3]
#guard rulebook.isFixture (.givenAccount 100)
#guard ! rulebook.isFixture (.withdraw 100)
#guard rulebook.describeStep (.one (.withdraw 150) true) == "withdraw 150"
#guard rulebook.describeStep (.one (.givenAccount 100) true) == "setup: an account with 100"
#guard (rulebook.reachedByAction {} (.givenAccount 100)).1.isEmpty
#guard (rulebook.vocabularyJson.getObjValD "actions").getArr?.toOption.map
    (fun cases => cases.map (·.getObjValD "fixture"))
  == some #[.bool true, .null]

#fails_with "both an action and a fixture"
  @[action, fixture] def Model.both (m : Model) : Outcome := m.pay ⟨1⟩
#end

def concurrentSetup : Scenario Unit := do
  together do
    givenAccount (balance := 100)
    withdraw (amount := 50)

#guard { rulebook with scenarios := [("mixed", concurrentSetup)] }.problems.any
  (·.contains "outside `together`")

end ReglurTests.Fixtures

namespace ReglurTests.Devices

@[action "install {model} in room {room}"]
structure Install where
  model : String
  room : Nat

@[action]
structure Disconnect where

structure Model where
  installed : Option (String × Nat) := none
deriving DecidableEq

abbrev Outcome := Reglur.Outcome Model Bool Reglur.Silent

-- Handlers need not follow declaration order or use the action's name.
@[handler]
def Model.clear (_ : Model) (_ : Disconnect) : Outcome := {
  model := {}
  returned := true
  announced := []
}

@[handler]
def Model.connect (current : Model) (request : Install) : Outcome := {
  model := { installed := some (request.model, request.room) }
  returned := current.installed.isNone
  announced := []
}

declare_actions

example : (perform {} (.install (room := 2) (model := "B"))).model.installed = some ("B", 2) := rfl

example : (perform { installed := some ("B", 2) } .disconnect).model = {} := rfl

end ReglurTests.Devices
