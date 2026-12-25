import Reglur

/-! Protocol controls for simultaneous requests and an observer-only failure. -/
namespace Admission
open Lean Reglur.Scenario

structure History where
  callbacks : List Nat := []
  ticket : Option (Reglur.Handle "ticket") := none
deriving DecidableEq, ToJson, FromJson

structure Model where
  held : Bool := false
  registered : List Nat := []
  history : History := {}
deriving DecidableEq

abbrev Outcome := Reglur.Outcome Model Bool String

@[action "acquire for {who}"]
def Model.acquire (m : Model) (who : Reglur.OwnName "participant") : Outcome :=
  ⟨!m.held && !who.text.isEmpty, [], { m with held := true, history.ticket := some 1 }⟩

@[action "present ticket {ticket}"]
def Model.present (m : Model) (ticket : Reglur.Handle "ticket") : Outcome :=
  ⟨m.history.ticket == some ticket, [], m⟩

@[action "register {number}"]
def Model.register (m : Model) (number : Nat) : Outcome :=
  ⟨true, [], { m with registered := number :: m.registered }⟩

@[action "run callbacks"]
def Model.schedule (m : Model) : Outcome := ⟨true, [], { m with history.callbacks := m.registered }⟩

declare_actions

@[observer]
def execution : Reglur.Observer Model History where
  name := "execution"
  sees := (·.history)

@[invariant "Each callback runs at most once."]
def unique (view : History) : Prop := view.callbacks.Nodup

@[invariant "Run the three callbacks in reverse registration order."]
def unwind (view : History) : Prop := view.callbacks = [] ∨ view.callbacks = [3, 2, 1]

@[invariant "Callback numbers start at one."]
def positive (view : History) : Prop := 0 ∉ view.callbacks

@[scenario "Competing requests"]
def race : Scenario Unit := do
  quickly do
    together do
      acquire "A"
      acquire "B"
  expect (← acquire "C") = false

@[scenario "Competing requests"]
def single : Scenario Unit := do
  expect (← acquire "D") = true
  expect (← present 1) = true

def pick (m : Model) : Reglur.Gen Action :=
  pure (if m.registered.length < 3 then .register (m.registered.length + 1) else .schedule)

declare_rulebook "Conformance controls" where
  laws := laws_for% execution [unique, unwind, positive]
  tags := [(``race, ["race"])]
  pickAction := pick
  randomScenarios := 40
  shortest := 5
  longest := 6

#guard Id.run do
  let .ok plan := rulebook.plan { scenarios := ["Admission.race"] }
    | return false
  let [item] := plan.cases
    | return false
  let draft := rulebook.writeSteps ["race"] item.script.steps
  return item.position == 1 && draft.contains "quickly do" && draft.contains "together do"
    && draft.contains "\"C\""
    && (rulebook.plan { tags := ["race"] }).toOption.any (·.cases.length == 1)
    && !(rulebook.plan { scenarios := ["Competing requests"] }).isOk
    && !(rulebook.plan { tags := ["unknown"] }).isOk
    && !(rulebook.plan { tags := ["race"], exclude := ["race"] }).isOk
    && !(rulebook.plan { scenarios := ["Admission.single"], seeds := [1] }).isOk

#guard Id.run do
  let .ok plan := rulebook.plan { seeds := [1], laws := ["Admission.unwind"] }
    | return false
  let [item] := plan.cases
    | return false
  let edition : Reglur.Edition := ⟨rulebook.fingerprint, "original", none⟩
  let .ok saved :=
      Reglur.Replay.save edition .compare [] item rulebook.isFixture ⟨"old", #[], .passed⟩
    | return false
  let changed := { rulebook with pickAction := some fun _ => pure .schedule }
  let .ok (_, replay) := Reglur.Replay.load changed edition saved false
    | return false
  let newBuild := { edition with book := "different" }
  return item.position == 4 && plan.checks.map (·.position) == [2]
    && replay.cases.head?.any (·.script.steps == item.script.steps)
    && !(Reglur.Replay.load changed newBuild saved false).isOk
    && (Reglur.Replay.load changed newBuild saved true).isOk
    && !(Reglur.Replay.load changed edition (saved.setObjVal! "digest" "wrong") true).isOk
    && !(Reglur.Replay.load changed { edition with vocabulary := some "different" } saved true).isOk

end Admission

def main := Admission.rulebook.main
