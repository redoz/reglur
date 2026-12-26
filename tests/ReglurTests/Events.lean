import Reglur
import ReglurTests.Support

namespace ReglurTests.Events

structure Model where
  remaining : Nat := 0
deriving DecidableEq, Lean.FromJson

abbrev Outcome := Reglur.Outcome Model Nat String

@[fixture "a timer with {minutes} minutes remaining"]
def Model.prepare (_ : Model) (minutes : Nat) : Outcome := ⟨minutes, [], ⟨minutes⟩⟩

@[action "read the timer"]
def Model.readTimer (m : Model) : Outcome := ⟨m.remaining, [], m⟩

@[event "{minutes} minutes pass"]
structure Elapsed where
  minutes : Nat

@[handler]
def Model.advance (m : Model) (elapsed : Elapsed) : Outcome :=
  let left := m.remaining - elapsed.minutes
  ⟨left, if m.remaining > 0 && left == 0 then ["Time is up"] else [], ⟨left⟩⟩

#fails_with "cannot be both an event"
  @[action, event] def Model.conflict (m : Model) : Outcome := m.readTimer
#end

#fails_with "cannot be both an event"
  @[event, fixture] def Model.conflict (m : Model) : Outcome := m.readTimer
#end

declare_actions

@[observer]
def timer : Reglur.Observer Model Model where
  name := "Timer"
  sees := id

@[transition "The remaining time cannot increase"]
def countsDown (before after : Model) := after.remaining ≤ before.remaining

open Reglur.Scenario

@[scenario "The timer expires"]
def expires : Scenario Unit := do
  prepare 2
  elapsed 2
  expect (← announced) = ["Time is up"]
  let left ← readTimer
  expect left = 0

declare_rulebook "Timer" where
  laws := laws_for% timer [countsDown]
  participants := some {
    system := "Timer"
    requester := fun _ => some { role := "User" }
    notification := fun message => ⟨{ role := "User" }, message⟩ }
  processes := [⟨"Passage of time", .step "Two minutes pass" (.elapsed 2)⟩]

#guard rulebook.stepKind (.prepare 2) == .fixture
#guard rulebook.stepKind (.elapsed 2) == .event
#guard rulebook.stepKind .readTimer == .action
#guard rulebook.rulesBreakLaws.isEmpty
-- No example or expectation can cause this failure: publication checks
-- the event's transition law on the process branch itself.
private def broken := {
  rulebook with
  scenarios := []
  perform := fun (m : Model) (a : Action) =>
    match a with
    | .elapsed _ => ⟨0, [], ⟨m.remaining + 1⟩⟩
    | _ => perform m a
}
#guard match broken.reportData with
  | .error problem => problem.contains "The remaining time cannot increase"
  | .ok _ => false

-- A catch-all requester does not turn the passage of time into a user request.
#guard Id.run do
  let .ok data := rulebook.reportData
    | return false
  let .arr #[group] := data.getObjValD "useCases"
    | return false
  let .arr #[request] := group.getObjValD "requests"
    | return false
  let map := data.getObjValD "useCaseMap"
  unless map.getObjValD "goals" == Lean.toJson [(``Model.readTimer).toString]
      && (Reglur.Reader.text map "svg").contains "data-pursues=\"0 0\"" do
    return false
  let .arr #[story] := data.getObjValD "examples"
    | return false
  let .arr #[setup, occurrence, reading] := story.getObjValD "steps"
    | return false
  let .arr #[process] := data.getObjValD "processes"
    | return false
  let .arr #[choice] := process.getObjValD "choices"
    | return false
  let interaction := occurrence.getObjValD "interaction"
  let .arr #[notice] := interaction.getObjValD "notifications"
    | return false
  let .arr #[check] := occurrence.getObjValD "modelChecks"
    | return false
  let source := (``Elapsed).toString
  let refs := (data.getObjValD "occurrences").getObjValD source
  let .arr entries := data.getObjValD "catalog"
    | return false
  let some entry := entries.find? (·.getObjValD "id" == .str source)
    | return false
  -- The example returns zero. This does not make zero the event's general response.
  unless entry.getObjValD "responses" == .null && !(entry.getObjValD "statement").isNull
      && entry.getObjValD "handler" == .str (``Model.advance).toString do
    return false
  unless setup.getObjValD "modelChecks" == .null && check.getObjValD "status" == .str "kept"
      && choice.getObjValD "source" == .str source
      && refs.getObjValD "requirements" == Lean.toJson [(``countsDown).toString]
      && refs.getObjValD "positions" == Lean.toJson [(1, 2)] do
    return false
  return request.getObjValD "declaration" == .str (``Model.readTimer).toString
    && setup.getObjValD "kind" == .str "fixture" && setup.getObjValD "interaction" == .null
    && reading.getObjValD "kind" == .str "action" && interaction.getObjValD "kind" == .str "event"
    && interaction.getObjValD "requester" == .null
    && notice.getObjValD "message" == .str "Time is up"
    && choice.getObjValD "interaction" == interaction.setObjVal! "notifications" (.arr #[])
    && choice.getObjValD "checks" == Lean.toJson [0]

-- A requester is optional information, not a way to classify a step.
#guard Id.run do
  let .ok [story] := { rulebook with participants := none }.examples
    | return false
  let .arr #[_, occurrence, reading] := story.getObjValD "steps"
    | return false
  return occurrence.getObjValD "kind" == .str "event" && reading.getObjValD "kind" == .str "action"

private def simultaneous : Scenario Unit := do
  together do
    readTimer
    readTimer
  elapsed 2

#guard Id.run do
  let .ok data := { rulebook with scenarios := [("Parallel", simultaneous)] }.reportData
    | return false
  let index := data.getObjValD "occurrences"
  let group := index.getObjValD (``Model.readTimer).toString
  let later := index.getObjValD (``Elapsed).toString
  return group.getObjValD "positions" == Lean.toJson [(1, 1)]
    && later.getObjValD "positions" == Lean.toJson [(1, 2)]
    && group.getObjValD "requirements" == .arr #[]
    && later.getObjValD "requirements" == Lean.toJson [(``countsDown).toString]

#guard (Action.input.elapsed (.elapsed 7)).map (·.minutes) == some 7
#guard (Action.input.elapsed .readTimer).isNone
#guard Action.input.readTimer .readTimer == some ()

end ReglurTests.Events
