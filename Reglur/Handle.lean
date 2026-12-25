import Lean.Data.Json

/-!
# Handles: names the system under test chooses

Some names are not up to the rulebook. A booking's number, an order's id: the
system under test (SUT) makes them up, and on a SUT that others are using too
nobody can say in advance what they will be.

A handle stands for such a name. The rules count: the first booking is 1, the
next is 2. A scenario takes the handle from the step that made the thing, as
in `let .booked number ← book ...`, or writes `1` and means "the first
booking made here", whatever the SUT calls it.

The runner does the translating. The first time the rules expect a handle it
has not seen and the SUT shows a name in that place, the runner pairs the two.
From then on it sends the SUT's name wherever an action mentions the handle,
and expects the SUT's name wherever the rules expect the handle.

    /-- A booking's number. -/
    abbrev BookingNumber := Reglur.Handle "booking"

The text says what kind of thing is named. Handles of different kinds are
paired separately. A driver sees every handle as text.
-/

namespace Reglur

open Lean

/--
A name the SUT chooses, as the rules know it: the first of its kind is 1,
the next 2, and so on.
-/
structure Handle (kind : String) where
  index : Nat
deriving DecidableEq, Hashable, Ord, Inhabited

instance {kind : String} {index : Nat} : OfNat (Handle kind) index := ⟨⟨index⟩⟩

instance {kind : String} : Repr (Handle kind) := ⟨fun handle _ => repr handle.index⟩

instance {kind : String} : ToString (Handle kind) := ⟨fun handle => toString handle.index⟩

/--
How a handle is written before the runner has translated it. A driver
never sees this.
-/
instance {kind : String} : ToJson (Handle kind) where
  toJson handle := Json.mkObj [("$handle", Json.mkObj [("kind", kind), ("index", handle.index)])]

/-- The kind and index, if this piece of JSON is a handle not yet translated. -/
def handleIn (json : Json) : Option (String × Nat) := do
  let .obj parts := json
    | none
  guard (parts.size == 1)
  let some (.obj body) := parts.get? "$handle"
    | none
  guard (body.size == 2)
  let .str kind ← body.get? "kind"
    | none
  let index ← (← body.get? "index").getNat?.toOption
  return (kind, index)

/--
A law reads the model's index or a stable hash of the SUT's name.
The hash need not equal the model's index and can collide.
-/
instance {kind : String} : FromJson (Handle kind) where
  fromJson?
    | .str name => .ok ⟨(hash name).toNat⟩
    | other =>
      match handleIn other with
      | some (k, index) =>
        if k == kind then .ok ⟨index⟩ else .error s!"expected a {kind}, got a {k}"
      | none => .error s!"expected the SUT's name for a {kind}, got {other.compress}"

/--
Which of the SUT's names goes with which handle, as far as the runner has
learned in this scenario.
-/
abbrev Names := List ((String × Nat) × String)

namespace Names

/-- Without a fallback, an unresolved handle prevents comparison. -/
partial def fill? (names : Names) (unknown : String → Nat → Option Json) : Json → Option Json
  | .arr items => Json.arr <$> items.mapM (fill? names unknown)
  | json@(.obj parts) =>
    match handleIn json with
    | some (kind, index) =>
      match names.lookup (kind, index) with
      | some name => some (.str name)
      | none => unknown kind index
    | none =>
      Json.mkObj
        <$> parts.toList.mapM fun (key, value) => do return (key, ← fill? names unknown value)
  | other => some other

/-- Replace every handle with its binding or the supplied fallback. -/
def fill (names : Names) (unknown : String → Nat → Json) (json : Json) : Json :=
  (fill? names (fun k i => some (unknown k i)) json).get!

/--
What a driver is sent for a handle the SUT never named, such as the number
of a booking that was never made: text that is no SUT's name for anything.
-/
def neverNamed (kind : String) (index : Nat) : Json := .str s!"?{kind}-{index}"

/-- How a handle the SUT has yet to name reads in a report. -/
def yetToBeNamed (kind : String) (_ : Nat) : Json := .str s!"(a new {kind})"

/--
Learn names by laying what the rules expect over what the SUT shows. Where
the rules expect a handle that has no name yet and the SUT shows text, that
text becomes its name, unless another handle of the same kind already has it:
a SUT that gives two things one name is wrong.
-/
partial def learn (names : Names) (expected actual : Json) : Names :=
  match handleIn expected with
  | some (kind, index) =>
    match actual with
    | .str name =>
      if (names.lookup (kind, index)).isSome then
        names
      else if names.any fun ((otherKind, _), other) => otherKind == kind && other == name then
        names
      else
        ((kind, index), name) :: names
    | _ => names
  | none =>
    match expected, actual with
    | .arr expectedItems, .arr actualItems =>
      (expectedItems.toList.zip actualItems.toList).foldl
        (fun names (expectedItem, actualItem) => learn names expectedItem actualItem)
        names
    | .obj parts, .obj _ =>
      parts.toList.foldl
        (fun names (key, value) =>
          match actual.getObjVal? key with
          | .ok actualValue => learn names value actualValue
          | .error _ => names)
        names
    | _, _ => names

end Names

end Reglur
