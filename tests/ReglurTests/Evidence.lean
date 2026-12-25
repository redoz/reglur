import Reglur

namespace ReglurTests.Evidence
open Lean Reglur

private def history : Seen := {
  action := some "schedule"
  returned := .bool true
  before := []
  after := []
  announced := .arr #[]
}

private def test (answer : Except String (Option Bool)) :=
  Law.ofCheck "same title" (fun _ => answer)

#guard Id.run do
  let laws :=
    [test (.ok none), test (.ok (some true)), test (.ok (some false)), test (.error "unreached")]
  let checks := evaluateLaws laws { history with announced := .null }
  return checks.visited == 3 && checks.results == #[(1, .incomplete), (2, .broken)]
    && checks.problem.isNone && (checks.stoppedAt laws).isSome

#guard Id.run do
  let checks := evaluateLaws [test (.error "missing"), test (.ok (some true))] history
  return checks.visited == 1 && checks.results == #[(0, .unreadable)]
    && checks.problem == some "missing"

#guard Id.run do
  let anonymous := test (.ok (some true))
  let named := Law.fromDeclaration `Book.check anonymous
  let bound := [named.bindAs `left, named.bindAs `right]
  return anonymous.key.isNone && (checkSelection [named, anonymous] ["Book.check"]).isOk
    && (checkSelection bound ["Book.check"]).toOption.any (·.length == 2)
    && (checkSelection bound ["Book.check:right"]).toOption.any (·.map (·.position) == [2])
    && !(checkSelection [named, named] []).isOk && !(checkSelection [named] ["check"]).isOk

#guard Id.run do
  let initial : Reglur.Evidence.Cursor := {}
  let event := Json.mkObj [("step", toJson 1)]
  let next := initial.advance event
  let line := (Json.mkObj [("cursor", toJson next), ("event", event)]).compress
  return (initial.read line).isOk && !(next.read line).isOk
    && !(initial.read (line.replace "step" "changed")).isOk && !(initial.read "{").isOk

#guard Id.run do
  let policy : Audit.Policy := { privateFields := ["name"] }
  let .ok raw := Json.parse "{\"people\":[{\"name\":\"Jo\",\"id\":1}]}"
    | return false
  return (policy.publish raw).compress == "{\"people\":[{\"id\":1}]}"

#guard Id.run do
  let row : Audit.Requirement := ⟨"Book.limit", "R01", "", "", #[], #[], #[], 0, #[], 1, {}⟩
  let needs : Audit.Policy := { requireEvidence := ["Book.limit"] }
  let driver := { needs with requireDriver := ["*"] }
  return (needs.missing row).isNone && (driver.missing row).isSome
    && (driver.missing { row with evaluations := row.evaluations.record .broken }).isNone
    && (needs.missing {
      row with
      inspections := 0
      evaluations := row.evaluations.record .incomplete
    }).isSome

end ReglurTests.Evidence
