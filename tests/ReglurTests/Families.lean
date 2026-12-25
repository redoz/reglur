import Reglur

namespace ReglurTests.Families
open Reglur.Scenario

structure Model where
  count : Nat := 0
deriving DecidableEq

@[action "add {amount}"]
def Model.add (model : Model) (amount : Nat) : Reglur.Outcome Model Nat Reglur.Silent :=
  ⟨model.count + amount, [], ⟨model.count + amount⟩⟩

@[action "reset"]
def Model.reset (_ : Model) : Reglur.Outcome Model Nat Reglur.Silent := ⟨0, [], {}⟩

declare_actions

def additions : Reglur.Family (Scenario Unit) where
  name := `Tests.additions
  tags := ["edge"]
  rows :=
    [0, 1, 2].map fun n => (
      [("amount", toString n)],
      do
        let total ← add n
        expect total = n
    )

declare_rulebook "Table" where
  families := [additions]
  goals := [
    .response "zero" Action.input.add (fun _ result => result == 0),
    ⟨"changed", fun before _ out => before != out.model⟩
  ]
  pickAction := some fun _ => pure (.add 1)

#eval rulebook.check

#guard Id.run do
  let bad := fun (fields : List Reglur.Family.Parameters) =>
    !{
      additions with
      rows := fields.map fun values => (values, (pure () : Scenario Unit))
    }.validate.isOk
  return bad [] && bad [[]] && bad [[("", "0")]] && bad [[("a=b", "0")]]
    && bad [[("a", "1"), ("a", "2")]] && bad [[("a", "1")], [("a", "1")]]
    && bad [[("a", "1")], [("b", "2")]]

#guard Id.run do
  let other := { additions with name := `Tests.other }
  let book := { rulebook with families := [additions, other], randomScenarios := 3 }
  let selection : Reglur.Selection := {
    families := ["Tests.other"]
    parameters := [("amount", "1")]
  }
  let .ok [item] := (book.plan selection).map (·.cases)
    | return false
  return item.position == 8 && item.origin == .row "Tests.other" [("amount", "1")]
    && (book.plan).toOption.any (·.cases.length == 3)
    && !(book.plan { selection with seeds := [1] }).isOk
    && !(book.plan { selection with families := [] }).isOk
    && !(book.plan { selection with families := ["unknown"] }).isOk
    && !({ book with families := [other, other] }.plan selection).isOk
    && !(book.searchBaseline selection true false).isOk
    && [true, false].all (fun driver =>
      (book.searchBaseline selection false driver).toOption.any
        (fun cases => cases.map (·.position) == [8]))

#guard Id.run do
  let filter : Reglur.Selection := {
    families := ["Tests.additions"]
    parameters := [("amount", "2"), ("amount", "0")]
  }
  let .ok plan := rulebook.plan filter
    | return false
  return plan.cases.map (·.position) == [1, 3]
    && (rulebook.examples.toOption.map List.length == some 0)
    && !(rulebook.plan { filter with parameters := [("amount", "3")] }).isOk
    && !(rulebook.plan { filter with exclude := ["edge"] }).isOk
    && rulebook.everythingToReach == ["zero", "changed"] && rulebook.reachedByModel {} == []
    && (rulebook.reachedByAction {} .reset).1 == []
    && (rulebook.reachedByAction {} (.add 0)).1 == ["zero"]
    && (rulebook.reachedByAction {} (.add 1)).1 == ["changed"]

#guard !{ rulebook with goals := rulebook.goals ++ rulebook.goals }.validateGoals.isOk
#guard !{ rulebook with goals := [⟨" ", fun _ _ _ => true⟩] }.validateGoals.isOk
#guard ({ rulebook with stepKind := fun _ => .fixture }.reachedByAction {} (.add 1)).1.isEmpty

#guard Id.run do
  let original := Reglur.Replay.Signature.mismatch 5 (some "orders") "callbacks"
  return original.atStep 1 == some (.mismatch 1 (some "orders") "callbacks")
    && original.atStep 1 != some (.mismatch 1 (some "orders") "ticket")
    && original.atStep 1 != some (.mismatch 1 (some "payments") "callbacks")
    && (Reglur.Replay.Signature.violation 3 "winner").atStep 1 != some (.violation 1 "capacity")

end ReglurTests.Families
