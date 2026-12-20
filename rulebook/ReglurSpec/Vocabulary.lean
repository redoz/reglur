import ReglurSpec.Protocol

namespace ReglurSpec.Protocol.Vocabulary
open Lean

chapter "Generating a driver" where
  description := "Generate a typed driver from vocabulary version 1. This file describes the boundary, not the model or rules. The driver connects those types to the system under test. Vocabulary version 1 and driver protocol 2 are independent."

private def text (j : Json) (key : String) : Option String :=
  (j.getObjValAs? String key).toOption

private def entries (j : Json) (key : String) : Option (List Json) :=
  (j.getObjValAs? (List Json) key).toOption

/-- Use the decimal Lean UInt64 hash of the compact JSON object before adding fingerprint. Sort object keys as Lean.Json does. A generator copies this string into the driver's hello reply without recalculating it. -/
@[invariant "The vocabulary identifies its version, rulebook and exact contents"]
def header (file : Json) : Prop :=
  let contents := file.getObj?.toOption.map fun obj => Json.obj (obj.erase "fingerprint")
  (file.getObjValD "reglur" == toJson (1 : Nat)) ∧ (text file "rulebook").isSome ∧
    text file "fingerprint" = contents.map (fun body => toString (hash body.compress))

/-- A reference {"ref":"Booking"} looks up Booking under types. Use the unqualified type name, followed for applied types by Of and the argument labels in order. Refuse distinct types with the same label. Lists and arrays share {"list":T}; {"option":T} adds null. A {"handle":"booking"} travels as text. OwnName is string. -/
partial def shape (types value : Json) : Bool :=
  match value with
  | .str name => ["nat","int","bool","string"].contains name
  | .obj fields =>
    match fields.toList with
    | [("handle", .str _)] => true
    | [("ref", .str name)] => (types.getObjVal? name).isOk
    | [("list", item)] | [("option", item)] => shape types item
    | _ => false
  | _ => false

def named (items : List Json) : Bool :=
  (items.all fun item => (text item "name").any fun n => !n.isEmpty && !n.endsWith "?") &&
    decide (items.map (text · "name")).Nodup

def fields (types owner : Json) (key : String) : Bool :=
  (entries owner key).any fun items =>
    named items && items.all fun item => shape types (item.getObjValD "type")

/-- Each type is {"record":[fields]} or {"choice":[cases]}. A case has name and fields. Each field has name and type. Preserve declaration order. Reject anonymous fields and names ending in ?. Recursive references name the type instead of expanding it again. -/
@[invariant "Every named type is a record or choice. Resolve every field type, including nested references."]
def definitions (file : Json) : Prop :=
  let types := file.getObjValD "types"
  (types.getObj?.toOption.any fun table => table.toList.all fun (_,entry) =>
    match entry.getObj?.toOption.map (·.toList) with
    | some [("record", _)] => fields types entry "record"
    | some [("choice", _)] => (entries entry "choice").any fun cases =>
        named cases && cases.all fun c => fields types c "fields"
    | _ => false) = true

/-- An actions entry has name and inputs (a list of fields). Include fixture:true only for setup. returned is the common response type. announced is one notice type, or null for Silent. Each observers entry has name for code, shownAs for sightings, slow for scheduling and view for the record reference. An @[observer] must return a structure even for a single value: use a record with a total field rather than Nat. Reject a scalar view at rulebook assembly. -/
@[invariant "Generate a method for every action and fixture, and a record-valued method for every observer"]
def interfaceShape (file : Json) : Prop :=
  let types := file.getObjValD "types"
  shape types (file.getObjValD "returned") ∧
    (file.getObjVal? "announced").toOption.any (fun t => t.isNull || shape types t) ∧
    (entries file "actions").any (fun actions => named actions && actions.all fun a =>
      fields types a "inputs" && (a.getObjVal? "fixture").toOption.all (· == .bool true)) ∧
    (entries file "observers").any (fun observers => named observers && observers.all fun o =>
      (text o "shownAs").isSome && ((o.getObjValD "slow").getBool?).isOk &&
      (text (o.getObjValD "view") "ref").any fun name => ((types.getObjValD name).getObjVal? "record").isOk)

inductive Target where
  | csharp | rust

structure DriverType where
  target : Target
  primitive : String

/-- C# uses IReadOnlyList<T>, nullable T?, records and enums or closed record hierarchies. Generate PascalCase methods on the abstract Driver. Rust uses Vec<T>, Option<T>, structs and enums, with snake_case methods on the Driver trait. Wire names retain their original spelling. Reject numbers that cannot be represented. -/
@[rule "Map vocabulary primitives to the driver's native types. Handles are strings in both languages."]
def representation (input : DriverType) (output : Option String) : Prop :=
  output = match input.target, input.primitive with
    | .csharp, "nat" | .csharp, "int" => some "int"
    | .rust, "nat" => some "u32"
    | .rust, "int" => some "i32"
    | _, "bool" => some "bool"
    | .csharp, "string" | .csharp, "handle" => some "string"
    | .rust, "string" | .rust, "handle" => some "String"
    | _, _ => none

/-- Start creates a new driver world. Dispatch actions with their named inputs, collect announcements since the previous step, and call the requested observers. C# supports together. The Rust host must report that it cannot execute a concurrent group rather than silently serialising it. -/
@[rule "Accept a concurrent request only in a driver that supports concurrent execution"]
def concurrency (target : Target) (supported : Bool) : Prop :=
  supported = match target with | .csharp => true | .rust => false

instance (file : Json) : Decidable (header file) := by unfold header; infer_instance
instance (file : Json) : Decidable (definitions file) := by unfold definitions; infer_instance
instance (file : Json) : Decidable (interfaceShape file) := by unfold interfaceShape; infer_instance

def validate (file : Json) : Except String Unit := do
  unless decide (header file) do throw "wrong vocabulary version, title or fingerprint"
  unless decide (definitions file) do throw "invalid record or choice"
  unless decide (interfaceShape file) do throw "invalid driver interface"

end ReglurSpec.Protocol.Vocabulary
