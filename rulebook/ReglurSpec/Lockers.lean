import Fixtures.Lockers
import ReglurSpec.Language

namespace ReglurSpec.Execution.Identity
open Lean

inductive Marker where
  | handle (kind : String) (index : Nat)
  | own (kind text : String)
deriving DecidableEq, Repr

def markerJson : Marker → Json
  | .handle kind index => Json.mkObj [("$handle", Json.mkObj [("kind",kind),("index",toJson index)])]
  | .own kind text => Json.mkObj [("$own", Json.mkObj [("kind",kind),("text",text)])]

def recognised (value : Json) : Option Marker := do
  let marker ← if let .ok body := value.getObjVal? "$handle" then do
      pure <| Marker.handle (← (body.getObjValAs? String "kind").toOption)
        (← (body.getObjValAs? Nat "index").toOption)
    else do
      let body ← (value.getObjVal? "$own").toOption
      pure <| Marker.own (← (body.getObjValAs? String "kind").toOption)
        (← (body.getObjValAs? String "text").toOption)
  guard (value == markerJson marker)
  return marker

@[rule "Recognise a model identity only when the whole value is the exact marker for its kind and value."]
def modelMarker (value : Json) (result : Option Marker) : Prop :=
  result = recognised value

run_meta do
  addDocStringCore ``modelMarker ("Before translation, Lean.ToJson writes a Handle as {\"$handle\":{\"kind\":\"pass\",\"index\":0}} and an OwnName as {\"$own\":{\"kind\":\"journalist\",\"text\":\"Ada\"}}. Use the actual kind string. Require exactly these keys at both levels, in any order. The index is a Lean JSON Nat (including zero, without a driver integer limit); kind and text are strings, including empty strings. Never trim, normalise or coerce. These two shapes are reserved in model JSON.\n\n" ++
    "Reglur.handleIn gives some (kind,index) and Reglur.ownNameIn gives some text for their respective markers. Otherwise return none. An unrecognised object is ordinary data: keep its keys and recursively visit its values. Visit array elements in order. markOwnNames run changes only own names. Names.fill bindings unknown changes only handles, calling unknown kind index for each unbound handle. Apply marking before filling. Use Names.neverNamed for requests. Neither operation interprets strings as markers.\n\n" ++
    "Rulebook.foresee marks own names in the request, response and announcements but leaves handles for later binding. For captions, shown replaces handles with their numeric indices and own names with their original text, then uses compact JSON except that a top-level string reads without quotes. Structured example inputs, responses and views retain the model markers.\n\n" ++
    "Pressroom: for run r, issue sends Ada-r. If the driver returns serial P7, holder Ada-r and note Ada, and announces P7, inspectPass sends the same three strings. A numeric serial or a marker object in the response disagrees with the model.\n\n```lean\n" ++
    (include_str "../cleanroom/declarations/Pressroom.lean").trimAscii.toString ++ "\n```")

inductive IdentityType where
  | handle (kind : String)
  | own (kind : String)

structure IdentityInput where
  expected : IdentityType
  value : Json

def decoded (input : IdentityInput) : Option Marker :=
  match input.expected, input.value with
  | .handle kind, .str text => some (.handle kind (hash text).toNat)
  | .own kind, .str text => some (.own kind text)
  | expected, value => (recognised value).filter fun m =>
    match expected, m with
    | .handle kind, .handle k _ | .own kind, .own k _ => kind == k
    | _, _ => false

/-- Lean.FromJson reads both model values and observations for laws. A marker must match the requested type and kind exactly. Reject every other non-string, including an unwrapped number, a missing or surplus field, a wrong kind and a malformed payload. For a driver string the handle index is Lean's (hash text).toNat, not the model's allocation number. This is a hash, not a guarantee of uniqueness. Keep observed own names exactly as received, including any run suffix. -/
@[rule "Decode a matching model marker or a string for a law. Reject other identity values."]
def decodedIdentity (input : IdentityInput) (answer : Option Marker) : Prop :=
  answer = decoded input

structure ReportedIdentity where
  expected : Marker
  run : String
  known : Reglur.Names
  actual : Json

def agrees (input : ReportedIdentity) : Bool :=
  match input.expected, input.actual with
  | .own _ text, .str actual =>
    actual == if input.run.isEmpty then text else text ++ "-" ++ input.run
  | .handle kind index, .str actual =>
    input.known.all fun ((k,i),name) => k != kind || ((i == index) == (name == actual))
  | _, _ => false

/-- Match identities in responses, known announcements and requested sightings as strings only. This is a comparison, not FromJson decoding. A mismatch rules out that history. Names.learn bindings expected actual adds new nonconflicting pairs at matching positions and skips missing, non-string or conflicting occurrences. Keep checking agreement separately. Names.yetToBeNamed renders an unresolved handle as (a new kind) for diagnostics only. That spelling and ?kind-index are ordinary strings when returned by the driver. Neither permits two handles of one kind to share a name. -/
@[rule "A driver identity must be a string consistent with the run and every existing binding, even if it looks like a diagnostic."]
def reportedIdentity (input : ReportedIdentity) (accepted : Bool) : Prop :=
  accepted = agrees input

structure Occurrence where
  kind : String
  index : Nat
  reported : Option Json

structure NameDiscovery where
  known : Reglur.Names
  occurrences : List Occurrence

def discovered (input : NameDiscovery) : Reglur.Names :=
  input.occurrences.foldl (fun known item =>
    match item.reported with
    | some (.str text) =>
      let key := (item.kind,item.index)
      if (known.lookup key).isNone && agrees ⟨.handle item.kind item.index,"",known,.str text⟩ then
        (key,text) :: known
      else known
    | _ => known) input.known

/-- Visit expected handles in array order and in ascending Lean string order of object keys, descending into each child before the next sibling. Take the actual value at that path or none if absent. Prepend each new binding. Discovery alone does not accept a report: a later string cannot repair an earlier mismatch. -/
@[rule "Learn the first available name for each handle. A missing, non-string or conflicting occurrence adds no binding."]
def learnedNames (input : NameDiscovery) (result : Reglur.Names) : Prop :=
  result = discovered input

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
