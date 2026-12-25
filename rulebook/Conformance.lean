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

deriving instance FromJson for Action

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

@[rule "When two participants compete for an available ticket, grant one request and record the ticket."]
def oneWinner (_ : Unit) (answer : List Bool × Bool) : Prop :=
  (answer.1 = [true, false] ∨ answer.1 = [false, true]) ∧ answer.2 = true

def competition :=
  (rules_for% [oneWinner]).onGroup execution
    (fun requests before => do
      let [Action.acquire a, .acquire b] := requests
        | none
      guard (a != b && before.ticket.isNone)
      return ())
    (fun (replies : List Bool) after => (replies, after.ticket.isSome))

@[scenario "Competing requests", illustrates [oneWinner]]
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

def competitions : Reglur.Family (Scenario Unit) where
  name := `Admission.competitions
  rows :=
    [0, 2, 4].map fun count => (
      [("count", toString count)],
      do
        for i in [:count] do
          register (i + 1)
        race
    )

declare_rulebook "Conformance controls" where
  laws := (laws_for% execution [unique, unwind, positive]) ++ competition
  tags := [(``race, ["race"])]
  families := [competitions]
  goals := [
    .response "Acquisition refused" Action.input.acquire (fun _ granted => !granted),
    ⟨"Run registered callbacks", fun before action out =>
      (Action.input.schedule action).isSome && !before.registered.isEmpty &&
      out.model.history.callbacks == before.registered⟩
  ]
  pickAction := pick
  randomScenarios := 40
  shortest := 5
  longest := 6

#guard Id.run do
  let [law] := competition
    | return false
  let seen : Reglur.Seen := {
    action := none
    group := [toJson (Action.acquire "A"), toJson (Action.acquire "B")]
    returned := toJson [true, false]
    announced := .arr #[]
    before := [("execution", toJson ({} : History))]
    after := [("execution", toJson ({ ticket := some 1 } : History))]
  }
  return law.binding == .group && (law.check seen).toOption == some (some true)
    && (law.check { seen with returned := toJson [false, false] }).toOption == some (some false)
    && (law.check { seen with after := seen.before }).toOption == some (some false)
    && !(law.check { seen with returned := toJson [true] }).isOk
    && !(law.check { seen with after := [] }).isOk
    && (law.check { seen with action := seen.group.head?, group := [], before := [] }).toOption
      == some none

#guard Id.run do
  let .ok (story :: _) := rulebook.examples
    | return false
  let .arr #[group, later] := story.getObjValD "steps"
    | return false
  let .arr checks := group.getObjValD "modelChecks"
    | return false
  return !(group.getObjVal? "response").isOk
    && (group.getObjValD "writtenOrder").getObjValD "response" == toJson [true, false]
    && checks.any (fun c =>
      c.getObjValD "index" == toJson 3 && c.getObjValD "status" == .str "kept")
    && later.getObjValD "response" == .bool false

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
  let edition : Reglur.Edition := {
    vocabulary := rulebook.fingerprint
    book := "original"
    driver := none
  }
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

#guard Id.run do
  let positions := fun selection driver =>
    (rulebook.searchBaseline selection false driver).toOption.map
      (List.map Reglur.PlannedCase.position)
  let seeds : Reglur.Selection := { seeds := [10, 0, 10] }
  let named : Reglur.Selection := { scenarios := ["Admission.single", "Admission.race"] }
  let excluded : Reglur.Selection := { exclude := ["race"] }
  return positions seeds true == some [3, 13] && positions seeds false == some [3, 13]
    && positions named true == some [1, 2] && positions excluded false == some [2]
    && positions excluded true == some (List.range' 2 41)
    && !(rulebook.searchBaseline seeds true false).isOk
    && !(rulebook.searchBaseline { seeds := [40] } false true).isOk
    && !(rulebook.plan { laws := ["Admission.unwind"], mode := some .compare }).isOk
    && !(rulebook.plan { laws := ["unwind"] }).isOk

#guard Id.run do
  let .ok [item] := (rulebook.plan { seeds := [0] }).map (·.cases)
    | return false
  let original : Reglur.Edition := {
    vocabulary := rulebook.fingerprint
    book := "same"
    driver := none
  }
  let saved := fun edition =>
    Reglur.Replay.save edition .compare [] item rulebook.isFixture ⟨"original", #[], .passed⟩
  let .ok legacy := saved original
    | return false
  let payload := (legacy.getObjValD "recording").getObjValD "edition"
  if (payload.getObjVal? "implementation").isOk then return false
  return
    [({ revision? := some "r1" } : Reglur.Implementation), { dependencyDigest? := some "a" }].all
      fun identity =>
        let updated := { original with implementation? := some identity }
        let current := saved updated
        let accepts := fun edition file => (Reglur.Replay.load rulebook edition file false).isOk
        current.toOption.any fun file =>
          accepts updated file && ! accepts original file && ! accepts updated legacy

end Admission

def main := Admission.rulebook.main
