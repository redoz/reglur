import Lean.Data.Json

/-!
# Names the scenario chooses

A scenario says "Jane". On a system under test (SUT) that many runs are using
at the same moment, "Jane" in one run and "Jane" in another must not be the
same customer.

An own name is a name a scenario picks that belongs to its run alone.

    /-- A customer's name. Each run of a scenario has customers of its own. -/
    abbrev Customer := Reglur.OwnName "customer"

The scenario still writes `"Jane"`. The runner adds the run's own text on the
way out, so the driver and the SUT see `Jane-k7f3q2-014`, and it expects that
same name wherever the rules expect "Jane" in what comes back. The driver
passes it through as it is.

So what keeps runs apart is the type, which the rulebook's author gives once,
and not something every driver has to remember at every call. Text that is
not an own name travels exactly as written.

The text in the type says what kind of thing is named. It is for the reader:
own names of every kind are marked the same way.

A handle is the other kind of name: one the SUT chooses. See `Handle.lean`.
-/

namespace Reglur

open Lean

/-- A name the scenario chooses, which belongs to its run alone. -/
structure OwnName (kind : String) where
  text : String
deriving DecidableEq, Hashable, Ord, Inhabited

/-- Plain text is an own name, so a scenario writes `"Jane"`. -/
instance {kind : String} : Coe String (OwnName kind) := ⟨fun text => ⟨text⟩⟩

instance {kind : String} : Repr (OwnName kind) := ⟨fun name _ => repr name.text⟩

instance {kind : String} : ToString (OwnName kind) := ⟨fun name => name.text⟩

/--
How an own name is written before the runner has marked it. A driver never
sees this.
-/
instance {kind : String} : ToJson (OwnName kind) where
  toJson name := Json.mkObj [("$own", Json.mkObj [("kind", kind), ("text", name.text)])]

private def ownMarker (json : Json) : Option (String × String) := do
  let .obj parts := json
    | none
  guard (parts.size == 1)
  let some (.obj body) := parts.get? "$own"
    | none
  guard (body.size == 2)
  let .str kind ← body.get? "kind"
    | none
  let .str text ← body.get? "text"
    | none
  return (kind, text)

/--
Reading an own name back from what the SUT shows: the marked text, as it
is. Two read this way are equal exactly when the SUT's names are.
-/
instance {kind : String} : FromJson (OwnName kind) where
  fromJson?
    | .str text => .ok ⟨text⟩
    | other =>
      match ownMarker other with
      | some (k, text) => if k == kind then .ok ⟨text⟩ else .error s!"expected a {kind}, got a {k}"
      | none => .error s!"expected the name of a {kind}, got {other.compress}"

/-- The text, if this piece of JSON is an own name not yet marked. -/
def ownNameIn (json : Json) : Option String := (ownMarker json).map Prod.snd

/--
Mark every own name with the run's text: "Jane" in run `k7f3q2-014` is
`Jane-k7f3q2-014`. With no run, as in a report, the name stays as written.
-/
partial def markOwnNames (run : String) : Json → Json
  | .arr items => .arr (items.map (markOwnNames run))
  | json@(.obj parts) =>
    match ownNameIn json with
    | some text => .str (if run.isEmpty then text else s!"{text}-{run}")
    | none => Json.mkObj (parts.toList.map fun (key, value) => (key, markOwnNames run value))
  | other => other

end Reglur
