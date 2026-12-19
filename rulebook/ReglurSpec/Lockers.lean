import Fixtures.Lockers
import ReglurSpec.Language

namespace ReglurSpec.Execution.Identity
open Lean

structure Reservations where
  firstResponse : String
  secondResponse : String
  announcements : Option (List String)
  ledger : Option (List String)

/-- In the locker example the model issues keys 1 and 2 in allocation order. The driver reports a receipt for each request in written order. Only announcements and the ledger reveal allocation order. -/
def permitsOrder (r : Reservations) (order : List String) : Prop :=
  r.firstResponse ≠ r.secondResponse ∧
  (order = [r.firstResponse,r.secondResponse] ∨ order = [r.secondResponse,r.firstResponse]) ∧
  (∀ reported ∈ r.announcements.toList, reported = order) ∧
  (∀ shown ∈ r.ledger.toList, shown = order)

@[rule "Keep every allocation order that explains both receipts, the announcements and the ledger"]
def allocations (r : Reservations) (orders : List (List String)) : Prop :=
  orders.Nodup ∧ (∀ order ∈ orders, permitsOrder r order) ∧
    ∀ order ∈ [[r.firstResponse,r.secondResponse],[r.secondResponse,r.firstResponse]],
      permitsOrder r order → order ∈ orders

run_meta do
  addDocStringCore ``allocations ("Reserve two lockers together. If the receipts contain B and A, either name could mean key 1. A ledger of [A,B] or announcements [A,B] select A. If neither is available, firstKey can still be sent: it names no locker. Its response settles the choice. Sending openDoor 1 instead would require guessing. Expand for the complete source.\n\n```lean\n" ++
    (include_str "../Fixtures/Lockers.lean").trimAscii.toString ++ "\n```")

@[rule "If the ledger reports both names, every surviving order must match it"]
def agreesWithLedger (ledger : List String) (orders : List (List String)) : Prop :=
  ∀ order ∈ orders, order = ledger

@[evidence "Opposite allocation orders cannot both explain a reported ledger"]
theorem ledgerDeterminesOrder (r : Reservations) (orders : List (List String))
    (allowed : allocations r orders) (ledger : List String) (reported : r.ledger = some ledger) :
    agreesWithLedger ledger orders := by
  intro order present
  exact ((allowed.2.1 order present).2.2.2 ledger (by simp [reported])).symm

private def checkOrders (r : Reservations) : Bool := Id.run do
  let step : Reglur.Step Lockers.Action :=
    ⟨[.reserve ⟨"Jo"⟩, .reserve ⟨"Al"⟩], r.ledger.isSome⟩
  let receipts := [r.firstResponse,r.secondResponse].map fun name =>
    Json.mkObj [("keys",toJson [name]),("tag",.null)]
  let views := r.ledger.toList.map fun keys =>
    Json.mkObj [("observer","issued keys"),("view",Json.mkObj [("keys",toJson keys)])]
  let reply := Json.mkObj [("performedTogether",Json.mkObj [("returned",toJson receipts),
    ("announced",toJson r.announcements),("sightings",toJson views)])]
  let .ok ways := Lockers.rulebook.waysTogether {model := {},names := []} step reply | return false
  let orders := ways.map fun way => [1,2].filterMap fun index => way.names.lookup ("locker",index)
  letI : Decidable (allocations r orders) := by unfold allocations permitsOrder; infer_instance
  return decide (allocations r orders)

#guard [("B","A"),("A","A")].all fun (a,b) =>
  let reports := [none, some [], some ["A","B"], some ["B","A"], some ["A","A"]]
  reports.all fun notices => reports.all fun ledger => checkOrders ⟨a,b,notices,ledger⟩

end ReglurSpec.Execution.Identity
