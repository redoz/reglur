import Reglur

namespace Dispatch
open Reglur.Scenario

inductive Priority where
  | ordinary | urgent
deriving DecidableEq, Repr, Inhabited

inductive Answer where
  | wait | sendNow | queue
deriving DecidableEq, Repr

structure Request where
  priority : Priority
  pending : Nat
  capacity : Nat

structure Model where
  pending : Nat := 0
deriving DecidableEq

structure Desk where
  pending : Nat
  capacity : Nat
deriving Lean.FromJson, DecidableEq

namespace Routing
chapter "Routing" where
  description := "Decide when a parcel can leave."

/-- A full desk takes precedence over an urgent request. -/
@[rule "Choose the dispatch response"]
def decision (request : Request) (response : Answer) : Prop :=
  response = if request.pending = request.capacity then .wait
    else if request.priority = .urgent then .sendNow
    else .queue

@[action "submit {priority}"]
def submitParcel (m : Model) (priority : Priority) : Reglur.Outcome Model Answer String :=
  if m.pending = 2 then ⟨.wait, [], m⟩
  else if priority = .urgent then ⟨.sendNow, ["sent"], m⟩
  else ⟨.queue, [], ⟨m.pending + 1⟩⟩

namespace Capacity
chapter "Desk capacity"

@[invariant "Respect the limit"]
def bounded (d : Desk) : Prop := d.pending ≤ d.capacity

@[transition "Respect the limit"]
def fixed (before after : Desk) : Prop := after.capacity = before.capacity

@[transition "Preserve the complete desk"]
def unchanged (before after : Desk) : Prop := after = before

@[transition "Check both conditions"]
def mixed (before after : Desk) : Prop :=
  after.capacity = before.capacity ∧ after.pending % 2 = before.pending % 2
end Capacity
end Routing

declare_actions

@[observer]
def desk : Reglur.Observer Model Desk where
  name := "dispatch desk"
  sees m := ⟨m.pending,2⟩

namespace Examples
chapter "At the desk"

@[scenario "Urgency does not override capacity",
  illustrates [Routing.decision, Routing.Capacity.bounded]]
def full : Scenario Unit := do
  times 2 (submitParcel .ordinary)
  let answer ← submitParcel .urgent
  expect answer = Answer.wait

namespace Assurance
chapter "Assurance"
open Routing.Capacity

@[evidence "A desk compared with itself"]
theorem sameDesk (d : Desk) (_ : bounded d) : fixed d d ∧ unchanged d d :=
  ⟨rfl,rfl⟩
end Assurance
end Examples

declare_rulebook "Dispatch" where
  laws := laws_for% desk [Routing.Capacity.bounded, Routing.Capacity.fixed]
end Dispatch
