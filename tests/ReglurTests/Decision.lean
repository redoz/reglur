import Reglur.Context
import ReglurTests.Support

namespace ReglurTests.Decision

inductive Reply where
  | paid
  | refused
deriving DecidableEq, Repr

@[rule "Pay an affordable amount"]
def pay (amount : Nat) (response : Reply) : Prop := amount ≤ 100 → response = .paid

@[rule "Refuse withdrawals of 100 or more"]
def refuse (amount : Nat) (response : Reply) : Prop := amount ≥ 100 → response = .refused

def overlap := rules_for% [pay, refuse]

#guard Id.run do
  let explanation := overlap.diagnose 100 [.paid, .refused]
  return explanation.startsWith "Conflict"
    && explanation.contains "excluded by ReglurTests.Decision.pay"
    && explanation.contains "excluded by ReglurTests.Decision.refuse"

#guard (overlap.diagnose 99 [.paid, .refused]).startsWith "Only"
#guard (overlap.diagnose 100 [.paid]).startsWith "No answer in this sample"
#guard ((rules_for% [pay]).diagnose 101 [.paid, .paid]).contains "sample"
#guard ((rules_for% [pay]).diagnose 101 [.paid, .refused]).startsWith "Ambiguous"

@[rule "A refusal cannot increase the balance"]
def unchangedOrLess (before after : Nat) : Prop := after ≤ before

#guard ((rules_for% [unchangedOrLess]).diagnose 100 [99, 100]).startsWith "Ambiguous"

def balance : Reglur.Observer (Nat × Bool) Nat := { name := "balance", sees := Prod.fst }
def held : Reglur.Observer (Nat × Bool) Bool := { name := "held", sees := Prod.snd, slow := true }

def context :=
  (balance.context fun (amount : Nat) before held => (amount, before, held)).reading held

@[rule "Report the available amount and announce every withdrawal"]
def reported (input : Nat × Nat × Bool) (out : Reglur.Outcome Nat Nat Nat) : Prop :=
  out.returned = (if input.2.2 then 0 else input.2.1) ∧ out.announced = [input.1]
    ∧ out.model = input.2.1 - input.1

def rules := rules_for% [reported]
def checks := context.checks rules (fun n : Nat => if n > 0 then some n else none)

#fails_with "observing the updated model"
  def discardUpdate (d : Reglur.Decision rules) :=
    context.perform d (20, true) 2 fun _ => (20, true)
#end

#fails_with "entire model unchanged"
  def offset := (Reglur.Observer.mk "offset" false Nat.succ).context Nat.add
  def wrongObserver (r : Reglur.Rules Nat (Reglur.Effect Nat Nat)) (d : Reglur.Decision r) :=
    offset.silent d
#end

open Lean

def step : Reglur.Seen := {
  action := some (toJson 2)
  before := [("balance", toJson 20), ("held", toJson true)]
  after := [("balance", toJson 18)]
  returned := toJson 0
  announced := toJson [2]
}

#guard (context.read 2 step.before).toOption == some (context.prepare 2 (20, true))

#guard Id.run do
  let [law] := checks
    | return false
  let verdict := fun s => (law.check s).toOption
  return law.binding == .action && law.source == some ``reported && verdict step == some (some true)
    && verdict { step with returned := toJson 20 } == some (some false)
    && verdict { step with announced := toJson [2, 2] } == some (some false)
    && verdict { step with after := [("balance", toJson 20)] } == some (some false)
    && verdict { step with before := step.before.take 1 } == none
    && verdict { step with after := [] } == none && verdict { step with announced := .null } == none
    && verdict { step with action := none, group := [toJson 2, toJson 3] } == some none
    && verdict { step with action := some (toJson 0), before := [] } == some none

end ReglurTests.Decision
