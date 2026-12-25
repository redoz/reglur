import Courses
import ReglurSpec.Language

namespace ReglurSpec.Execution.Identity
open Lean

inductive Marker where
  | handle (kind : String) (index : Nat)
  | own (kind text : String)
deriving DecidableEq, Repr

def markerJson : Marker → Json
  | .handle kind index =>
    Json.mkObj [("$handle", Json.mkObj [("kind", kind), ("index", toJson index)])]
  | .own kind text => Json.mkObj [("$own", Json.mkObj [("kind", kind), ("text", text)])]

def recognised (value : Json) : Option Marker := do
  let marker ←
    if let .ok body := value.getObjVal? "$handle" then do
      pure <| Marker.handle (← (body.getObjValAs? String "kind").toOption)
        (← (body.getObjValAs? Nat "index").toOption)
    else do
      let body ← (value.getObjVal? "$own").toOption
      pure <| Marker.own (← (body.getObjValAs? String "kind").toOption)
        (← (body.getObjValAs? String "text").toOption)
  guard (value == markerJson marker)
  return marker

/--
Before translation, Lean.ToJson writes a Handle as {"$handle":{"kind":"pass","index":0}}. It writes an
OwnName as {"$own":{"kind":"journalist","text":"Ada"}}. Model JSON reserves these two shapes. Use the
actual kind string. At both levels, require exactly the keys shown, in any order. The index is a Lean
JSON Nat, including zero. The driver's integer limit does not apply. Both kind and text are strings and
can be empty. Do not trim, normalise or coerce values.

For a handle marker, Reglur.handleIn returns some (kind,index). For an own name marker, Reglur.ownNameIn
returns some text. For other values, each function returns none. Treat an unrecognised object as
ordinary data. Keep its keys. Visit its values recursively. Visit array elements in order.

markOwnNames run changes only own names. Names.fill bindings unknown changes only handles. For each
unbound handle, it calls unknown kind index. Apply marking before filling. For requests, use
Names.neverNamed. Neither operation interprets strings as markers.

Rulebook.foresee marks own names in the request, expected response and announcements. It leaves handles
for later binding. For captions, shown replaces handles with their numeric indices. It replaces own
names with their original text. It then uses compact JSON. For a top-level string, it omits the quotes.
Structured example inputs, expected responses and views retain the model markers.
-/
@[rule "For Reglur to recognise a model identity, the entire JSON value must match the marker for that kind and value."]
def modelMarker (value : Json) (result : Option Marker) : Prop := result = recognised value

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
  | expected, value =>
    (recognised value).filter fun m =>
      match expected, m with
      | .handle kind, .handle k _
      | .own kind, .own k _ =>
        kind == k
      | _, _ => false

/--
For laws, Lean.FromJson reads both model values and observations. A marker must match the requested type and kind exactly. Reject all other non-string values. These include unwrapped numbers and objects with missing or extra fields, the wrong kind or a malformed payload.

For a string from the driver, the handle index is Lean's (hash text).toNat. This hash does not use the model's allocation number or guarantee uniqueness. Keep observed own names exactly as received, including any run suffix.
-/
@[rule "For laws, Reglur must decode strings and matching model markers. It must reject all other identity values."]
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
    input.known.all fun ((k, i), name) => k != kind || ((i == index) == (name == actual))
  | _, _ => false

/--
In actual responses, known announcements and requested sightings, compare identities as strings only. This comparison does not use FromJson decoding. A mismatch rules out that history. Names.learn bindings expected actual adds new pairs at matching positions if they do not conflict. It skips missing, non-string or conflicting occurrences. Check agreement separately.

For diagnostics only, Names.yetToBeNamed displays an unresolved handle as (a new kind). If the driver returns that spelling or ?kind-index, treat it as an ordinary string. Neither spelling permits two handles of one kind to share a name.
-/
@[rule "Even if an identity looks like a diagnostic, the driver must report it as a string. The string must agree with the run and every existing binding."]
def reportedIdentity (input : ReportedIdentity) (accepted : Bool) : Prop := accepted = agrees input

structure Occurrence where
  kind : String
  index : Nat
  reported : Option Json

structure NameDiscovery where
  known : Reglur.Names
  occurrences : List Occurrence

def discovered (input : NameDiscovery) : Reglur.Names :=
  input.occurrences.foldl
    (fun known item =>
      match item.reported with
      | some (.str text) =>
        let key := (item.kind, item.index)
        if (known.lookup key).isNone
            && agrees ⟨.handle item.kind item.index, "", known, .str text⟩ then
          (key, text) :: known
        else
          known
      | _ => known)
    input.known

/--
In arrays, visit expected handles in array order. In objects, visit keys in ascending Lean string order. Finish each child before visiting its next sibling. Use the actual value at that path. If the value is absent, use none. Prepend each new binding. Discovery alone does not establish agreement. A later string cannot correct an earlier mismatch.
-/
@[rule "For each handle, Reglur must learn the first available name. Missing, non-string or conflicting occurrences must not add bindings."]
def learnedNames (input : NameDiscovery) (result : Reglur.Names) : Prop := result = discovered input

structure Reservations where
  firstResponse : String
  secondResponse : String
  announcements : Option (List String)
  ledger : Option (List String)

/--
The model issues invitations 1 and 2 in allocation order. The responses
identify the codes in request order. The invitation history and announcements
identify them in issue order.
-/
def permitsOrder (r : Reservations) (order : List String) : Prop :=
  r.firstResponse ≠ r.secondResponse
    ∧ (order = [r.firstResponse, r.secondResponse] ∨ order = [r.secondResponse, r.firstResponse])
    ∧ (∀ reported ∈ r.announcements.toList, reported = order)
    ∧ (∀ shown ∈ r.ledger.toList, shown = order)

/--
Invite Jo and Al together. If the responses contain B and A, either code
could identify invitation 1. If the history or announcements show [A,B],
A identifies invitation 1. Without that evidence, using invitation 1 to
claim a seat would require guessing the code.
-/
@[rule "Reglur must retain exactly the allocation orders that explain both invitation responses, the reported announcements and the invitation history."]
def allocations (r : Reservations) (orders : List (List String)) : Prop :=
  orders.Nodup ∧ (∀ order ∈ orders, permitsOrder r order)
    ∧ ∀ order ∈ [[r.firstResponse, r.secondResponse], [r.secondResponse, r.firstResponse]],
      permitsOrder r order → order ∈ orders

@[rule "If the invitation history reports both codes, every remaining allocation order must match the history."]
def agreesWithLedger (ledger : List String) (orders : List (List String)) : Prop :=
  ∀ order ∈ orders, order = ledger

@[evidence "Opposite allocation orders cannot both explain the reported invitation history."]
theorem ledgerDeterminesOrder
    (r : Reservations) (orders : List (List String)) (allowed : allocations r orders)
    (ledger : List String) (reported : r.ledger = some ledger)
    : agreesWithLedger ledger orders := by
  intro order present
  exact ((allowed.2.1 order present).2.2.2 ledger (by simp [reported])).symm

private def checkOrders (r : Reservations) : Bool := Id.run do
  let model := (Courses.perform {} .paidOrder).model
  let step : Reglur.Step Courses.Action := ⟨[.invite "Jo", .invite "Al"], r.ledger.isSome⟩
  let invited := fun (code : String) => Json.mkObj [("invited", Json.mkObj [("code", code)])]
  let receipts := [r.firstResponse, r.secondResponse].map invited
  let views :=
    (Courses.rulebook.expectedSightings step model "").map fun (name, view) =>
      let actual :=
        if name == Courses.invitations.name then view.setObjVal! "codes" (toJson r.ledger) else view
      Json.mkObj [("observer", name), ("view", actual)]
  let reply :=
    Json.mkObj [(
      "performedTogether",
      Json.mkObj [
        ("returned", toJson receipts),
        ("announced", toJson (r.announcements.map (·.map invited))), ("sightings", toJson views)
      ]
    )]
  let .ok ways := Courses.rulebook.waysTogether { model, names := [] } step reply
    | return false
  let orders :=
    ways.map fun way => [1, 2].filterMap fun index => way.names.lookup ("invitation", index)
  letI : Decidable (allocations r orders) := by unfold allocations permitsOrder; infer_instance
  return decide (allocations r orders)

#guard [("B", "A"), ("A", "A")].all fun (a, b) =>
  let reports := [none, some [], some ["A", "B"], some ["B", "A"], some ["A", "A"]]
  reports.all fun notices => reports.all fun ledger => checkOrders ⟨a, b, notices, ledger⟩

end ReglurSpec.Execution.Identity
