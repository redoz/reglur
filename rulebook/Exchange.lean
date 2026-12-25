import Courses

/-!
The two-step exchange used to check Reglur's protocol. Select one written
scenario and one law without changing the course vocabulary or handlers.
-/
namespace Exchange
open Lean Courses

def exampleBook := {
  rulebook with
  scenarios := rulebook.scenarios.filter (·.1 == "Add twice")
  randomScenarios := 0
  laws := rulebook.laws.filter (·.source == some ``Orders.monotone)
}

/--
Scripted observations for a two-seat order followed by three more seats.
Only the customer-facing total varies. Keep the order register independent.
-/
def views (count total : Nat) : List (String × Json) :=
  let seats :=
    (List.range count).map fun i => {
      number := i + 1
      orderNumber := 1
      price := if count < 4 then 5000 else 4000
      : Seat
    }
  let orders := if count == 0 then [] else [Order.mk 1 .draft]
  [
    ("order summary", toJson (Summary.mk total false)),
    ("orders", toJson (Register.mk orders seats)), ("invitation history", toJson ({} : Invitations))
  ]

def reply (first : Bool) (total : Nat) : Json :=
  let sightings :=
    (views (if first then 2 else 5) total).map fun (name, view) =>
      Json.mkObj [("observer", name), ("view", view)]
  let notices := if first then [Notice.added] else [.added, .groupRateApplied]
  Json.mkObj [(
    "performed",
    Json.mkObj [
      ("returned", toJson (Response.added total (!first))),
      ("announced", toJson notices), ("sightings", toJson sightings)
    ]
  )]

def observeTotals (lastTotal : Nat) : Except String (Bool × Bool) := do
  let [script] := exampleBook.scripts
    | throw "expected the Add twice script"
  let [law] := exampleBook.laws
    | throw "expected the order total law"
  unless script.steps.length == 2 do
    throw "expected two additions"
  let mut model := exampleBook.start
  let mut matchesModel := true
  let mut keepsLaw := true
  let mut before := exampleBook.observers.map fun o => (o.name, o.sees model)
  for step in script.steps, actual in [reply true 2, reply false lastTotal] do
    let (_, expected, notices, next) := exampleBook.foresee { model, names := [] } step [0]
    let views := exampleBook.expectedSightings step next ""
    let report ← Reglur.readReport (views.map Prod.fst) actual step.reportKey
    let (_, mismatch) ← Reglur.compareReport [] expected notices views report
    matchesModel := matchesModel && mismatch.isNone
    let some ok ←
        law.check {
          action := step.actions.head?.map toJson
          returned := report.returned
          announced := report.announced
          before
          after := report.sightings
        }
      | throw "order total law did not apply"
    keepsLaw := keepsLaw && ok
    before := report.sightings
    model := next
  return (matchesModel, keepsLaw)

end Exchange
