import Fixtures.Tally

namespace Tally
open Lean

def reply (total : Nat) : Json :=
  Json.mkObj [("performed", Json.mkObj [("returned",toJson total), ("announced",toJson ["added"]),
    ("sightings", .arr #[Json.mkObj [("observer","display"), ("view", Json.mkObj [("total",total)])]])])]

/-- Replay the two observations through Reglur's comparison and law checks.
The second actual total comes from the caller, independently of the model. -/
def observeTotals (lastTotal : Nat) : Except String (Bool × Bool) := do
  let [script] := rulebook.scripts | throw "expected one Tally script"
  let [law] := rulebook.laws | throw "expected one Tally law"
  unless script.steps.length == 2 do throw "expected two additions"
  let mut model := rulebook.start
  let mut matchesModel := true
  let mut keepsLaw := true
  let mut before := [("display",Json.mkObj [("total",toJson model.total)])]
  for step in script.steps, total in [2,lastTotal] do
    let (_,expected,notices,next) := rulebook.foresee {model, names := []} step [0]
    let views := rulebook.observers.map fun o => (o.name, o.sees next)
    let actual := reply total
    let (_,mismatch) ← Reglur.checkAnswer [] expected notices views actual
    matchesModel := matchesModel && mismatch.isNone
    let report ← Reglur.readReport ["display"] actual "performed"
    let some ok ← law.check { action := none, returned := report.returned,
                              announced := report.announced, before, after := report.sightings }
      | throw "Tally law did not apply"
    keepsLaw := keepsLaw && ok
    before := report.sightings
    model := next
  return (matchesModel, keepsLaw)

end Tally
