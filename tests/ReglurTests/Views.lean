import Reglur

namespace ReglurTests.Views
open Lean Reglur.Scenario

structure Model where
  count : Nat := 0
deriving DecidableEq

inductive Change where
  | same
  | added (amount : Nat)
deriving DecidableEq

@[action "add {amount}"]
def Model.add (model : Model) (amount : Nat) : Reglur.Outcome Model Nat Reglur.Silent :=
  let count := model.count + amount
  ⟨count, [], ⟨count⟩⟩

declare_actions

@[observer]
def total : Reglur.Observer Model Nat where
  name := "total"
  sees := (·.count)

@[observer]
def positive : Reglur.Observer Model (Option Nat) where
  name := "positive"
  sees m := if m.count > 0 then some m.count else none

@[observer]
def changes : Reglur.Observer Model (List Change) where
  name := "changes"
  sees m := [if m.count > 0 then .added m.count else .same]
  slow := true

@[observer]
def caption : Reglur.Observer Model (Option String) where
  name := "counter label"
  sees m := if m.count > 0 then some "inUse" else none

@[scenario "Larger than a signed 32-bit integer"]
def large : Scenario Unit := do
  quickly do add 0
  expect (← add 4294967296) = 4294967296

declare_rulebook "Views"

#eval rulebook.check

#guard Id.run do
  let some observers := (rulebook.vocabularyJson.getObjValD "observers").getArr?.toOption
    | return false
  let .ok expected :=
      Json.parse r#"["nat",{"option":"nat"},{"list":{"ref":"Change"}},{"option":"string"}]"#
    | return false
  let .ok report := rulebook.reportData
    | return false
  let .ok [story] := rulebook.examples
    | return false
  let .ok #[first, last] := (story.getObjValD "steps").getArr?
    | return false
  return Json.arr (observers.map (·.getObjValD "view")) == expected
    && report.getObjValD "stringViews" == toJson ["counter label"]
    && (first.getObjValD "views").getArr?.toOption.any (·.size == 3)
    && (last.getObjValD "views").getArr?.toOption.any (·.size == 4)

#guard Id.run do
  let sighting := Json.mkObj [("observer", "positive"), ("view", .null)]
  let report := fun views =>
    Json.mkObj [("performed", Json.mkObj [("returned", toJson 0), ("sightings", Json.arr views)])]
  return (Reglur.readReport ["positive"] (report #[sighting]) "performed").isOk
    && !(Reglur.readReport ["positive"] (report #[]) "performed").isOk

end ReglurTests.Views
