import ReglurSpec.Protocol
import ReglurSpec.Unicode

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

private def distinctFromNull (item : Json) : Bool :=
  !(item.getObjVal? "option").isOk

/-- A reference {"ref":"Booking"} looks up Booking under types. Use the unqualified type name, followed for applied types by Of and the argument labels in order. Refuse distinct types with the same label. Lists and arrays share {"list":T}; {"option":T} adds null. A {"handle":"booking"} travels as text. OwnName is string. -/
private partial def typeShape (types : Option Json) (value : Json) : Bool :=
  match value with
  | .str name => ["nat","int","bool","string"].contains name
  | .obj fields =>
    match fields.toList with
    | [("handle", .str _)] => true
    | [("ref", .str name)] => types.all fun table => (table.getObjVal? name).isOk
    | [("list", item)] => typeShape types item
    | [("option", item)] => distinctFromNull item && typeShape types item
    | _ => false
  | _ => false

def shape (types : Json) := typeShape (some types)

structure AppliedType where
  head : String
  arguments : List String

@[rule "Give each concrete type one name. Keep the arguments in declaration order."]
def specialization (concrete : AppliedType) (label : String) : Prop :=
  label = concrete.head ++
    (if concrete.arguments.isEmpty then "" else "Of" ++ String.join concrete.arguments)

structure ConstructorArgument where
  constructor : AppliedType
  remaining : Nat
  supplied : List String

@[rule "Complete a named type constructor at the field that uses it. Keep the arguments it already has."]
def completeConstructor (input : ConstructorArgument) (field : AppliedType) : Prop :=
  input.supplied.length = input.remaining ∧
  field.head = input.constructor.head ∧
  field.arguments = input.constructor.arguments ++ input.supplied

private def canBuild (known : List String) (definition : Json) : Bool :=
  let possible := fun (fields : List Json) => fields.all fun field =>
    (text (field.getObjValD "type") "ref").all known.contains
  (entries definition "record").any possible ||
    (entries definition "choice").any fun cases =>
      cases.any fun c => (entries c "fields").any possible

def constructible (types : Json) : Bool := Id.run do
  let some table := types.getObj?.toOption | return false
  let mut known : List String := []
  for _ in [:table.size] do
    let next := table.toList.filterMap fun (name, entry) =>
      if canBuild known entry then some name else none
    if next.length == known.length then break
    known := next
  return table.toList.all fun (name, entry) =>
    known.contains name || entries entry "choice" == some []

@[invariant "Every record and every choice with cases has at least one finite value."]
def finiteValues (file : Json) : Prop :=
  constructible (file.getObjValD "types") = true

run_meta do
  addDocStringCore ``specialization ("Expand reducible aliases. Use the unqualified Lean name. For a type with arguments add Of once, then concatenate the recursively formed labels without separators. Use Nat, String, List, Array and Option in labels even when the JSON shape is a number, text, an array or null. A label is opaque to a driver generator. Do not split it at Of or emit a generic native type.\n\n" ++
    "Substitute the concrete types for the constructor parameters before reading the fields. Parameters are not fields. Include one definition for each distinct named type reached through fields or the interface. Reuse its reference even while describing it. Supply missing JSON encoders for the concrete types, retaining the usual container encodings.\n\n" ++
    "Routes: PlanOfNatOptionOfString has two fields of PathOfNat and one of PathOfOptionOfString. Each via.rest refers to its own specialization. In Rust construct a leg with PathOfNat::Via { point: 2, rest: Box::new(PathOfNat::Stop) }. The corresponding C# value is new PathOfNat.Via(2, new PathOfNat.Stop()). Both encode as {\"via\":{\"point\":2,\"rest\":\"stop\"}}. No type argument or box travels in JSON.\n\n```lean\n" ++
    (include_str "../cleanroom/drivers/Routes.lean").trimAscii.toString ++ "\n```\n\n" ++
    "C#:\n\n```csharp\n" ++ (include_str "../cleanroom/drivers/Routes.cs").trimAscii.toString ++
    "\n```\n\nRust:\n\n```rust\n" ++ (include_str "../cleanroom/drivers/Routes.rs").trimAscii.toString ++ "\n```\n\n" ++
    "Support types and named type constructors as parameters. Reject indexed inductives and value parameters at declare_rulebook before deriving encoders or expanding fields. Tower has a ground case, but following above would require a new index at every step.\n\n```lean\n" ++
    (include_str "../cleanroom/drivers/Tower.lean").trimAscii.toString ++ "\n```")
  addDocStringCore ``completeConstructor ("A parameter such as F : Type → Type takes a type constructor, not a value or a callback. After expanding reducible aliases, accept List, Array, Option or a named unindexed record or choice with one or more type arguments still to supply. Each remaining input must be a type. Keep a partial constructor's existing arguments in its label. Do not list the partial constructor under types. Only completed types used on the boundary need definitions.\n\n" ++
    "Readings: Series (Tagged String) Bool is SeriesOfTaggedOfStringBool. Its readings field is Tagged String Bool, a reference to TaggedOfStringBool. Series List Nat instead has an array of numbers and Series Option Nat has a nullable number. The field key readings is required in all three. No parameter, constructor name or type argument is sent with the value. The same rules apply to cases and recursive fields.\n\n" ++
    "As for other action inputs, provide Lean's equality, display and default instances where needed. For a field of type F α the corresponding assumption must concern F α, not just α. Supply missing JSON encoders after substitution, including for enclosing types. For example, if Outer α contains Series List α, Outer Nat must encode that field as a record containing an array of numbers. A driver reads ordinary vocabulary version 1. Reject an unknown reference or a type expression for applying a constructor in a vocabulary.\n\n```lean\n" ++
    (include_str "../cleanroom/drivers/Readings.lean").trimAscii.toString ++
    "\n```\n\nC#:\n\n```csharp\n" ++ (include_str "../cleanroom/drivers/Readings.cs").trimAscii.toString ++
    "\n```\n\nRust:\n\n```rust\n" ++ (include_str "../cleanroom/drivers/Readings.rs").trimAscii.toString ++ "\n```\n\n" ++
    "Reject anonymous functions, including an alias that expands to a lambda, even when applying one would produce a supported field. There is no constructor label to publish. Reject functions as data, and recheck all field requirements after substitution. In particular Series Option (Option Nat) has adjacent options. Transform fails at declare_rulebook.\n\n```lean\n" ++
    (include_str "../cleanroom/drivers/Transform.lean").trimAscii.toString ++ "\n```")
  addDocStringCore ``finiteValues ("At declare_rulebook and when reading a vocabulary check all definitions, even unused ones. Start with no known named values. A record needs all its fields. A choice needs one case with all its fields. An empty record and a fieldless case qualify immediately. Primitive values, handles, empty lists and absent options suffice without following any references inside them. A direct reference needs a value already known. Repeat until no new type qualifies. Reject remaining types except explicitly empty choices. Definition order does not matter.\n\n" ++
    "An empty choice is legal but supplies no value. For example, an optional Never can be absent, but a required Never cannot complete a record or end a recursion.\n\n" ++
    "A Rust box solves a storage problem only. It cannot end a chain. Endless is invalid even though the action sends no notices. Use Silent for no notices: it produces announced:null and no named definition.\n\n```lean\n" ++
    (include_str "../cleanroom/drivers/Endless.lean").trimAscii.toString ++ "\n```")

def named (items : List Json) : Bool :=
  (items.all fun item => (text item "name").any fun n => !n.isEmpty && !n.endsWith "?") &&
    decide (items.map (text · "name")).Nodup

private def validFields (names : List Json → Bool) (types owner : Json) (key : String) : Bool :=
  (entries owner key).any fun items =>
    names items && items.all fun item => shape types (item.getObjValD "type")

def fields := validFields named

private def validDefinitions (names : List Json → Bool) (types : Json) : Bool :=
  types.getObj?.toOption.any fun table => table.toList.all fun (_,entry) =>
    match entry.getObj?.toOption.map (·.toList) with
    | some [("record", _)] => validFields names types entry "record"
    | some [("choice", _)] => (entries entry "choice").any fun cases =>
        names cases && cases.all fun c => validFields names types c "fields"
    | _ => false

/-- Each type is {"record":[fields]} or {"choice":[cases]}. A case has name and fields. Each field has name and type. Preserve declaration order. Reject anonymous fields and names ending in ?. Recursive references name the type instead of expanding it again. -/
@[invariant "Every named type is a record or choice. Resolve every field type, including nested references."]
def definitions (file : Json) : Prop :=
  validDefinitions named (file.getObjValD "types") = true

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

inductive IdentityKind where
  | ownName
  | handle (literal : Option String)

/-- At declare_rulebook reduce the kind of Reglur.Handle to weak head normal form with Lean's default transparency. Require a string literal there, including the empty string. A definition of a literal works. Concatenation is not a literal. Do not evaluate arbitrary code to obtain one. Reject a missing literal at assembly. Reglur.OwnName erases its kind without this check. Apply these rules inside containers and fields too. -/
@[rule "Keep a handle's kind in the vocabulary. Describe an own name as text."]
def identityShape (kind : IdentityKind) (shape : Option Json) : Prop :=
  shape == match kind with
    | .ownName => some (.str "string")
    | .handle literal => literal.map fun k => Json.mkObj [("handle", .str k)]

structure DriverIdentity where
  target : Target
  wire : Json

@[rule "Pass the exact text to the driver. Reject nontext identities before calling it."]
def driverIdentity (input : DriverIdentity) (argument : Option (String × String)) : Prop :=
  let native := match input.target with
    | .csharp => "string"
    | .rust => "String"
  argument = input.wire.getStr?.toOption.map (native, ·)

run_meta do
  addDocStringCore ``driverIdentity ("The runner owns the bindings. The generated driver gets neither an index nor a binding table. Use the same text type for inputs, responses, notices and observations. Do not add or remove a suffix, interpret a leading question mark, or substitute a name in the codec. The driver looks up the supplied string in the system under test. Actions called lookup, bind and handles use the ordinary method naming rules.\n\n" ++
    "Marina: before issue, ?berth-7 is unknown. The system then assigns that very text to berth 1. Locate must now find it. Looking up an owner returns the latest berth, but earlier berths still exist. A new start clears the register.\n\n```lean\n" ++
    (include_str "../cleanroom/drivers/Marina.lean").trimAscii.toString ++
    "\n```\n\n```csharp\n" ++ (include_str "../cleanroom/drivers/Marina.cs").trimAscii.toString ++
    "\n```\n\n```rust\n" ++ (include_str "../cleanroom/drivers/Marina.rs").trimAscii.toString ++ "\n```")

structure RunText where
  id : String
  name : String

/-- The start factory receives the exact run and scenario strings. C#: Reglur.Driver.Run is a public sealed class with constructor (string id, string scenario), read-only string properties Id and Scenario and string methods Name(string plain) and Plain(string name). Reject null with ArgumentNullException naming the parameter. Equality is reference identity.

Rust: reglur_driver::Run implements Debug, Clone, PartialEq and Eq, comparing both strings. Run::new(id: impl Into<String>, scenario: impl Into<String>) constructs it. Borrow self for id() and scenario() returning &str, name(plain: &str) returning String and plain(name: &str) returning a slice borrowed from name, independent of the run's lifetime.

The two results below apply Name and Plain separately to the same input. Even an empty run id adds a hyphen. Plain removes one exact suffix, without case folding or Unicode normalization. These are explicit helpers, not automatic transformations. -/
@[rule "Append the run suffix on request and strip only one exact trailing copy."]
def runText (input : RunText) (results : String × String) : Prop :=
  let suffix := "-" ++ input.id
  results = (input.name ++ suffix, (input.name.dropSuffix suffix).toString)

structure FieldLayout where
  target : Target
  owner : String
  fieldType : Json
  types : Json

private def inlineReference (t : Json) : Option String :=
  text ((t.getObjVal? "option").toOption.getD t) "ref"

private def inlineChildren (types : Json) (name : String) : List String :=
  let definition := types.getObjValD name
  let fields := (entries definition "record").getD [] ++
    ((entries definition "choice").getD []).flatMap fun c => (entries c "fields").getD []
  fields.filterMap fun f => inlineReference (f.getObjValD "type")

-- A shortest return path visits each named definition at most once.
private def containsInline (types : Json) (owner : String) (pending : List String) : Nat → Bool
  | 0 => false
  | fuel + 1 => pending.contains owner ||
    containsInline types owner (pending.flatMap (inlineChildren types) |>.eraseDups) fuel

def needsBox (field : FieldLayout) : Bool :=
  match field.target with
    | .csharp => false
    | .rust => (inlineReference field.fieldType).any fun name =>
        containsInline field.types field.owner [name] (field.types.getObj?.toOption.map (·.size) |>.getD 0)

@[rule "In Rust box a field reference exactly when it closes a cycle without a list. C# uses ordinary record references."]
def recursiveLayout (field : FieldLayout) (boxed : Bool) : Prop :=
  boxed = needsBox field

structure TypeReferences where
  roots : List String
  fields : List (String × String)

def reachableTypes (graph : TypeReferences) : List String := Id.run do
  let mut names := graph.roots.eraseDups
  for _ in graph.fields do
    let before := names.length
    for (owner, child) in graph.fields do
      if names.contains owner && !names.contains child then names := child :: names
    if names.length == before then break
  return names

@[rule "Include exactly the concrete named types reachable from the interface, even when several types are declared together."]
def mutualTypes (graph : TypeReferences) (definitions : List String) : Prop :=
  let names := reachableTypes graph
  definitions.Nodup ∧ definitions.length = names.length ∧ definitions.all names.contains

structure TypePair where
  fields : List (String × String)
  first : String
  second : String

@[rule "Two concrete types belong to the same recursive group when each can reach the other through fields, including list items."]
def recursiveGroup (pair : TypePair) (together : Bool) : Prop :=
  let reaches := fun start finish =>
    (reachableTypes ⟨[start], pair.fields⟩).contains finish
  together = (reaches pair.first pair.second && reaches pair.second pair.first)

@[rule "A present optional value must be distinguishable from absence. Reject directly nested options."]
def optionalItem (item : Json) (accepted : Bool) : Prop :=
  accepted = distinctFromNull item

#guard !shape .null (Json.mkObj [("option", Json.mkObj [("option", .str "nat")])])
#guard shape .null (Json.mkObj [("option", Json.mkObj [("list", Json.mkObj [("option", .str "nat")])])])

run_meta do
  addDocStringCore ``recursiveGroup ("Follow the completed fields, not just the declarations in one mutual block. A user-defined container is an ordinary named record or choice. Keep its fields and tags in JSON. Do not follow a type argument that is never used in a field. Supply missing encoders for a recursive group together. Keep an existing encoder, including a generic one that becomes available with the item encoder. A list breaks an inline storage cycle, but its items still need encoders.\n\n" ++
    "Folders has three named types in one group: Entry, ContentsOfEntry and ShortcutOfEntry. Both an empty folder and a link without a target are finite values. Write them as {\"folder\":{\"items\":{\"children\":[]}}} and {\"link\":{\"destination\":{\"target\":null}}}. A bare list or an omitted target is invalid. Rust boxes the destination and the present target. The children vector already provides indirection, so neither items nor its children need a box.\n\n```lean\n" ++
    (include_str "../cleanroom/drivers/Folders.lean").trimAscii.toString ++
    "\n```\n\nC#:\n\n```csharp\n" ++ (include_str "../cleanroom/drivers/Folders.cs").trimAscii.toString ++
    "\n```\n\nRust:\n\n```rust\n" ++ (include_str "../cleanroom/drivers/Folders.rs").trimAscii.toString ++
    "\n```\n\nRedirects cannot finish: every Page requires a DestinationOfPage, which requires a Page. Reject it at assembly and when reading its vocabulary. A wrapper alone provides neither an empty value nor storage indirection. A choice with a fieldless case can provide a finite value. Check for adjacent options after substitution, including inside the wrapper.\n\n```lean\n" ++
    (include_str "../cleanroom/drivers/Redirects.lean").trimAscii.toString ++ "\n```")
  addDocStringCore ``mutualTypes ("Start from action and fixture inputs, responses, notices and observer views. Follow fields of every case or record, including through lists, arrays and options. Count only named definitions, not the containers. A mutual block does not make all its members reachable. Ignore unreachable siblings, even ones with unsupported fields. Validate every reachable field, including ones behind an existing encoder.\n\n" ++
    "Keep each specialization separate. Close a cycle with a reference to the same concrete type. Supply the missing encoders together so each can use the others. Use completed fields even for a parameter such as F : Type → Type. Preserve a supplied encoder for a member when encoding it inside another member. Do not generate a replacement or require an encoder for an unrelated sibling.\n\n" ++
    "Journeys needs RouteOfString and LegOfString. A finish ends the route. A pause refers back to a route. A travel contains a leg whose via contains another route. Write the actual nested values, with no block name, reference marker or box in JSON. Rust boxes all three inline links. Replacing next with a list breaks the cycle through Leg: neither link on that path needs a box. The pause still does.\n\n```lean\n" ++
    (include_str "../cleanroom/drivers/Journeys.lean").trimAscii.toString ++
    "\n```\n\nC#:\n\n```csharp\n" ++ (include_str "../cleanroom/drivers/Journeys.cs").trimAscii.toString ++
    "\n```\n\nRust:\n\n```rust\n" ++ (include_str "../cleanroom/drivers/Journeys.rs").trimAscii.toString ++
    "\n```\n\nLoop has no finite route or leg. Reject it at declare_rulebook and reject the equivalent vocabulary in either generator. An optional next would let the last leg finish with null. A cycle through required fields alone cannot finish unless some case offers a way out.\n\n```lean\n" ++
    (include_str "../cleanroom/drivers/Loop.lean").trimAscii.toString ++ "\n```")
  addDocStringCore ``recursiveLayout ("Describe a named type once, even when it refers back to itself. For every record field and every case field, follow references directly or through an option. Stop at a list. If the referenced type can reach the owner by this route, including zero steps, use Box<T> in Rust. Apply this to every link on a cycle, including cycles between different types. Put the box inside Option. Do not box top-level arguments, results or list elements. A box changes neither the vocabulary nor JSON. A recursive type is not Copy.\n\n" ++
    "Orchard: a cutting stores its parent as Plant in C# and Box<Plant> in Rust. Construct a Rust parent with Box::new(Plant::Seed). Decode a finite value to its full depth; a repeated type name is not an end marker. Reject a missing or invalid parent just as at the root.\n\n```lean\n" ++
    (include_str "../cleanroom/drivers/Orchard.lean").trimAscii.toString ++
    "\n```\n\nNursery: a list already provides indirection. Keep the standard list and option encoders even while deriving the enclosing type. A fork with no branches and no tip is {\"fork\":{\"branches\":[],\"tip\":null}}. Never derive new cases for List or Option. Lean may need an explicit DecidableEq for nested recursive action inputs. This book uses the tree as output.\n\n```lean\n" ++
    (include_str "../cleanroom/drivers/Nursery.lean").trimAscii.toString ++
    "\n```\n\nC#:\n\n```csharp\n" ++ (include_str "../cleanroom/drivers/Nursery.cs").trimAscii.toString ++
    "\n```\n\nRust:\n\n```rust\n" ++ (include_str "../cleanroom/drivers/Nursery.rs").trimAscii.toString ++ "\n```")
  addDocStringCore ``optionalItem ("Apply this test at every option in inputs, responses, notices and views, including inside lists and named definitions. At declare_rulebook and when reading a vocabulary reject an option whose immediate item is another option. Both none and some none would be null. Do not flatten them or invent a tag. Use a named choice when there are three distinct states.\n\nAmendment cannot be published:\n\n```lean\n" ++
    (include_str "../cleanroom/drivers/Amendment.lean").trimAscii.toString ++
    "\n```\n\nA list, record or choice between options keeps them distinct. Survey readings use IReadOnlyList<int?>? in C# and Option<Vec<Option<i32>>> in Rust. Preserve null, [], [null] and [0] as four different values.\n\n```lean\n" ++
    (include_str "../cleanroom/drivers/Survey.lean").trimAscii.toString ++ "\n```")

inductive NumberKind where
  | natural | signed

structure IntegerInput where
  target : Target
  kind : NumberKind
  token : String

def integerValue (input : IntegerInput) : Option Int := do
  let value ← input.token.toInt?
  guard (input.token == toString value || input.token == "-0")
  match input.kind, input.target with
  | .signed, _ => guard (-2147483648 ≤ value && value ≤ 2147483647)
  | .natural, .csharp => guard (0 ≤ value && value ≤ 2147483647)
  | .natural, .rust => guard (0 ≤ value && value ≤ 4294967295)
  return value

@[rule "Read a whole number only if its spelling and range are valid for the target type"]
def numberReading (input : IntegerInput) (result : Option Int) : Prop :=
  result = integerValue input

#guard integerValue ⟨.rust, .natural, "-0"⟩ == some 0
#guard integerValue ⟨.csharp, .natural, "2147483648"⟩ == none
#guard integerValue ⟨.rust, .natural, "2147483648"⟩ == some 2147483648
#guard integerValue ⟨.csharp, .signed, "1e2"⟩ == none

structure ObjectKeys where
  required : List String
  supplied : List String

@[rule "Require every declared key once, including optional fields. Ignore additional fields only after validating the JSON."]
def recordKeys (keys : ObjectKeys) (accepted : Bool) : Prop :=
  accepted = true ↔ keys.supplied.Nodup ∧ ∀ key ∈ keys.required, key ∈ keys.supplied

/-- This is the driver's exit status, not the runner's verdict. On an invalid request do not call the action. On an invalid response or notice do not report partial results. The scenario may already have changed the system under test. -/
@[rule "On a codec error, stop the driver with status 1, explain on standard error and send no reply for that request"]
def codecFailure (error : String) (exitAndReply : Nat × Option Json) : Prop :=
  error ≠ "" ∧ exitAndReply.1 = 1 ∧ exitAndReply.2.isNone

run_meta do
  addDocStringCore ``numberReading ("Use one UTF-8 JSON value per line. A number token consists of an optional minus and decimal digits. Reject leading zeros except for zero itself. Read -0 as zero and write 0. Never coerce text, a Boolean, a fraction or an exponent to an integer. In requests every number must fit a signed 64-bit integer, even in an extra field.\n\n" ++
    "Check the vocabulary type on both input and output. Signed integers range from -2147483648 to 2147483647. Naturals start at zero and end at 2147483647 in C# and 4294967295 in Rust. In particular C# must not write a negative int for a natural. Never wrap, clamp or round.\n\n" ++
    "Atlas: a map sheet contains rows of marks. A null stop is distinct from a point with null altitude. Keep every row, empty list, repeated mark and position in order. The three samples must return and announce exactly the supplied sheet.\n\n```lean\n" ++
    (include_str "../cleanroom/drivers/Atlas.lean").trimAscii.toString ++ "\n```")
  addDocStringCore ``recordKeys ("Check the entire request before reading the declared fields. Permit at most 128 nested objects and arrays counting the outer request. Decode escapes before comparing keys. Reject duplicate keys in every object, including unrecognized objects. Accept literal Unicode or equivalent escapes, combining surrogate pairs and rejecting isolated surrogates. Preserve the decoded text without case folding or normalization.\n\n" ++
    "Read record and case fields by exact name in any order. Ignore extra valid fields and omit them when writing. A choice still needs exactly one tag. Null represents an absent option. A present option uses the unwrapped item. An empty list, an empty string and a fieldless case are present values. Do not treat a missing key as null.\n\n" ++
    "Dispatch: compare a delivery with no following stops (null) to a delivery with an explicitly empty list ([]). The nested address can be a string tag or a case with its own fields.\n\n```lean\n" ++
    (include_str "../cleanroom/drivers/Dispatch.lean").trimAscii.toString ++ "\n```")

inductive Construction where
  | positionalRecord | initializedRecord | enumeration | closedRecord
  | namedStruct | variants
deriving DecidableEq

structure DataType where
  target : Target
  caseSizes : Option (List Nat)
  soleFieldReferencesOwner : Bool := false

@[rule "A C# choice needs a closed record if any case has fields. Rust uses an enum for every choice."]
def construction (input : DataType) (shape : Construction) : Prop :=
  shape = match input.target, input.caseSizes with
    | .csharp, none => if input.soleFieldReferencesOwner then .initializedRecord else .positionalRecord
    | .csharp, some sizes => if sizes.all (· == 0) then .enumeration else .closedRecord
    | .rust, none => .namedStruct
    | .rust, some _ => .variants

structure SelectedCase where
  tag : String
  parts : List (String × Json)

@[rule "Use a string for a fieldless case. Otherwise put its named fields under exactly one original case name."]
def choiceEncoding (selected : SelectedCase) (encoded : Json) : Prop :=
  (encoded == if selected.parts.isEmpty then Json.str selected.tag
    else Json.mkObj [(selected.tag, Json.mkObj selected.parts)]) = true

inductive EncoderSource where
  | existing | derived
deriving DecidableEq

structure EncoderAvailability where
  beforeParts : Bool
  afterParts : Bool

/-- At declare_rulebook validate the complete vocabulary from the Lean declarations first. A ToJson instance cannot make a function, adjacent options or any other unsupported type valid. Do not inspect sample output to infer types, field names, case tags or the fingerprint.

Start with Action, the response, the notice and each observer's view. Use ordinary Lean instance resolution for the concrete type, including local instances and priorities. If it succeeds, stop there. A supplied encoder for a whole value need not use the encoders of its fields. Do not generate instances for its parts unless needed separately.

Otherwise supply the missing encoders of the parts, including list and option items. Try resolution again: a generic encoder may now apply. Only then derive a missing encoder. Reuse an existing encoder for Action too. An action encoder supplied after declare_actions and before declare_rulebook takes precedence over derivation. -/
@[rule "Use an available JSON encoder. Derive one only if the type still needs it after its parts have encoders."]
def encoderSelection (available : EncoderAvailability) (source : EncoderSource) : Prop :=
  source = if available.beforeParts || available.afterParts then .existing else .derived

@[rule "An author's encoder must write the same JSON value as the declared representation of the original value."]
def faithfulEncoding (declared written : Json) : Prop :=
  (written == declared) = true

/-- Reject an unknown type reference at any nesting depth or a definition with more than one shape. Driver is reserved for the generated class or trait. Reject anonymous fields and trailing question marks. Within a record or a case require distinct generated fields. Within a choice require distinct generated cases, including after any suffix is added. Do not silently drop, merge or number them. -/
@[rule "Keep every field or case distinguishable after conversion to the target language"]
def distinctMembers (generated : List String) (accepted : Bool) : Prop :=
  accepted = decide generated.Nodup

run_meta do
  addDocStringCore ``faithfulEncoding ("Compare JSON values, not the order of object members or the spelling of escapes. Preserve every declared field and its value, list order, choice tags and the action envelope. Write null for an absent option. This obligation also applies to responses, notices and views.\n\n" ++
    "Parcels supplies a Label encoder. Derive the missing enclosing encoders. The second sample's first label must encode as {\"zone\":\"east\",\"priority\":null}. Reversing the key order is valid.\n\n```lean\n" ++
    (include_str "../cleanroom/drivers/Parcels.lean").trimAscii.toString ++ "\n```\n\n" ++
    "Assembly does not prove that arbitrary Lean code meets this obligation. Use the selected encoder's result without repairing it. The generator sees only the vocabulary. A driver receiving {\"area\":\"east\",\"priority\":null}, a missing priority key, a text priority or a bare string instead of this label must reject the request before calling the action. Exit 1 without a reply to that request.\n\n" ++
    "Readers ignore additional valid record fields, but a writer adding one has changed the JSON value. A driver receiving zone north instead of east reads north. It cannot infer the original zone. Successful decoding alone does not establish that the encoder preserved the value.")
  addDocStringCore ``construction ("Take the type name from the types table. A record has a record entry, not a list of case sizes. For a choice count the fields of each case in order. Preserve field and case order. At declare_actions Lean derives Repr, DecidableEq and Inhabited for Action. At least one action must supply a constructor Lean can inhabit. Freight derives Inhabited for its input types.\n\n" ++
    "C# 15: emit an internal sealed positional record. Exception: if its only field is the record itself, directly or through an option, the constructor would conflict with the copy constructor. Give that field a public required init property instead. Construct it with an initializer, for example new Link { Next = null }. Keep the original JSON field name next.\n\n" ++
    "For a choice use an internal enum if every case is fieldless. Otherwise emit an internal closed record with an internal sealed nested record for each case, even fieldless ones. Use PascalCase for properties and cases. If a nested record would have its enclosing type's name, append Case. Construct a fieldless nested record with new and empty parentheses.\n\n" ++
    "Freight: Ticket.ticket becomes Ticket.TicketCase. The wire tag remains ticket. Priority.next_day becomes Priority.NextDay.\n\n```lean\n" ++
    (include_str "../cleanroom/drivers/Freight.lean").trimAscii.toString ++
    "\n```\n\nC# construction and exhaustive matching:\n\n```csharp\n" ++
    (include_str "../cleanroom/drivers/Freight.cs").trimAscii.toString ++
    "\n```\n\nRust construction and exhaustive matching:\n\n```rust\n" ++
    (include_str "../cleanroom/drivers/Freight.rs").trimAscii.toString ++ "\n```")
  addDocStringCore ``choiceEncoding ("A record is an object. Read by original field name, not position. Write every field. Option.none is null, never a missing key. Read lists in order. Reject missing fields, wrong types, unknown or differently cased tags and multiple tags. Reject an object for a fieldless case, even with an empty or null payload. Actions use the same encoding. Apply these rules recursively to requests, responses, notices and views.\n\n" ++
    "Rust: emit a public struct with public snake_case fields or a public enum with PascalCase variants. Use unit variants for empty cases and named fields otherwise, even for one field. Escape keywords such as type with r#. Append an underscore to self, Self, super or crate when raw identifiers cannot be used. Derive Debug, Clone, PartialEq and Eq. Add Copy only when every field of every case permits it. Numbers and booleans permit it, options follow their item and named types follow their fields. Text, handles, lists and recursive cycles prevent Copy.\n\n" ++
    "Studio: the Swatch record contains a list of Ink choices. Ink is Copy but Swatch is not. The field type is Type in C# and r#type in Rust.\n\n```lean\n" ++
    (include_str "../cleanroom/drivers/Studio.lean").trimAscii.toString ++
    "\n```\n\nC#:\n\n```csharp\n" ++ (include_str "../cleanroom/drivers/Studio.cs").trimAscii.toString ++
    "\n```\n\nRust:\n\n```rust\n" ++ (include_str "../cleanroom/drivers/Studio.rs").trimAscii.toString ++ "\n```")

structure Member where
  target : Target
  name : String
  shownAs : Option String

def methodStem (target : Target) (name : String) : String :=
  match target with
  | .csharp => String.join ((name.splitOn "_").map Unicode.capitalize)
  | .rust => String.ofList (Unicode.snake "" name.toList)

inductive NameUse where
  | typeName | method | input | field | variant
deriving DecidableEq

def csharpKeywords := ("abstract as base bool break byte case catch char checked class const continue " ++
  "decimal default delegate do double else enum event explicit extern false finally fixed float for foreach " ++
  "goto if implicit in int interface internal is lock long namespace new null object operator out override " ++
  "params private protected public readonly ref return sbyte sealed short sizeof stackalloc static string " ++
  "struct switch this throw true try typeof uint ulong unchecked unsafe ushort using virtual void volatile " ++
  "while __arglist __makeref __reftype __refvalue").splitOn " "

def rustKeywords := ("abstract as async await become box break const continue do dyn else enum extern " ++
  "false final fn for gen if impl in let loop macro match mod move mut override priv pub ref return " ++
  "static struct trait true try type typeof unsafe unsized use virtual where while yield").splitOn " "

def nativeStem (target : Target) (role : NameUse) (name : String) : String :=
  match target, role with
    | _, .typeName | .csharp, .input => name
    | _, .variant => methodStem .csharp name
    | _, _ => methodStem target name

def identifier (target : Target) (role : NameUse) (name : String) : String :=
  let stem := nativeStem target role name
  match target with
    | .csharp =>
      if csharpKeywords.contains stem ||
        (role == .typeName && ["record", "file", "required", "scoped"].contains stem)
      then "@" ++ stem else stem
    | .rust =>
      if ["self", "Self", "crate", "super"].contains stem then stem ++ "_"
      else if rustKeywords.contains stem then "r#" ++ stem else stem

structure NativeName where
  target : Target
  role : NameUse
  original : String

def validName (input : NativeName) : Bool :=
  let stem := nativeStem input.target input.role input.original
  let csharp := match input.target with | .csharp => true | .rust => false
  Unicode.valid input.original csharp && Unicode.valid stem csharp && (csharp || stem != "_")

@[rule "Accept a name only if the original and the converted identifier are valid and already in canonical form."]
def unicodeName (input : NativeName) (accepted : Bool) : Prop :=
  accepted = validName input

@[rule "Apply keyword escapes after converting the name for its role. Keep the original spelling in JSON."]
def escaping (input : NativeName) (nativeName : String) : Prop :=
  nativeName = identifier input.target input.role input.original

/-- Jetty: neither generator imposes a length cutoff on a valid spelling. Preserve the complete wire key, even when removing underscores shortens a C# method or adding underscores lengthens a Rust method. Do not truncate, hash or reject a name solely for its length. Rust has no Reglur byte budget. Native compilation is a separate step. -/
@[rule "Length alone does not disqualify an identifier during source generation."]
def generatorSpelling (input : NativeName) (emitted : Option (String × String)) : Prop :=
  emitted = if validName input then
    some (identifier input.target input.role input.original, input.original) else none

structure MetadataName where
  role : NameUse
  /-- Final C# identifier after conversion and any Case suffix. -/
  spelling : String
  /-- Effective generated namespace, including Rulebook. -/
  generatedNamespace : String

/-- At .NET 11 compilation, measure the final metadata spelling in UTF-8 bytes, not characters, UTF-16 units or bytes in the JSON file. Exclude source escapes. For a top-level type count the namespace and separating dot. For a method, input, enum member or nested choice case count just its own name. For a record property include its compiler-generated backing field: the angle brackets and k__BackingField cost 17 bytes. This also covers fields of a mixed choice case. Private dispatch details must not impose the property limit on action parameters.

Jetty: 341 copies of 港 fit as a method, 342 do not. In Sample.Rulebook a type can occupy 1007 bytes. A property fits in 1006 bytes, but a parameter can use all 1023. An oversized emitted name causes compiler error CS7013, not generator diagnostic REGLUR001. Check every name, including Driver and Codec. Do not count display text or wire keys. -/
@[rule "Each C# metadata name must fit in 1023 UTF-8 bytes."]
def metadataLength (input : MetadataName) (fits : Bool) : Prop :=
  let name := (input.spelling.dropPrefix "@").toString
  let longest := match input.role with
    | .typeName => input.generatedNamespace.replace "@" "" ++ "." ++ name
    | .field => "<" ++ name ++ ">k__BackingField"
    | _ => name
  fits = decide (longest.utf8ByteSize ≤ 1023)

structure CSharpProject where
  rootNamespace : Option String
  additionalFiles : List String

inductive NamespaceSelection where
  | none | invalid | generated (name : String)
deriving DecidableEq

def namespacePart (part : String) : Bool :=
  if part.startsWith "@" then Unicode.valid (part.drop 1).toString true
  else Unicode.valid part true && !csharpKeywords.contains part

def selectedNamespace (project : CSharpProject) : NamespaceSelection :=
  let files := project.additionalFiles.filter (·.toLower.endsWith ".rulebook.json")
  let root := project.rootNamespace.getD ""
  if files.isEmpty then .none
  else if files.length > 1 then .invalid
  else if root.isEmpty then .generated "Rulebook"
  else if (root.splitOn ".").all namespacePart then .generated (root ++ ".Rulebook")
  else .invalid

@[rule "Put one C# vocabulary in the project's root namespace followed by Rulebook. With no root use Rulebook alone."]
def driverNamespace (project : CSharpProject) (selection : NamespaceSelection) : Prop :=
  selection = selectedNamespace project

structure RustModule where
  path : List String
  types : List String

def exportedPaths (input : RustModule) : List String :=
  let types := input.types.map (identifier .rust .typeName)
  (types ++ ["Driver", "FINGERPRINT", "session", "serve"]).map fun item =>
    String.intercalate "::" (input.path ++ [item])

@[rule "Export the Rust types, Driver, FINGERPRINT, session and serve directly in the module that invokes rulebook!"]
def moduleExports (input : RustModule) (paths : List String) : Prop :=
  paths.all (exportedPaths input).contains = true ∧ (exportedPaths input).all paths.contains = true

inductive PathLiteral where
  | other | raw | quoted (escapes : List Char)

/-- Count tokens inside rulebook! after Rust tokenisation. Only an unsuffixed string literal qualifies. A raw string uses its contents unchanged, with any valid number of delimiter hashes. For a quoted string list the character following each escape introducer, consuming both characters together. Decode an escaped backslash or double quote to that character. Reject other escapes, including hexadecimal and Unicode escapes and line continuations. A byte string, parenthesised expression or nested macro is not a string literal. A trailing comma is another token. -/
@[rule "Give rulebook! one path literal. Use a raw string or escape only backslashes and double quotes."]
def macroArgument (tokens : List PathLiteral) (accepted : Bool) : Prop :=
  accepted = match tokens with
    | [.raw] => true
    | [.quoted escapes] => escapes.all fun c => c == '\\' || c == '"'
    | _ => false

inductive MacroIssue where
  | argument | manifest | read | json | version | types | rulebook | fingerprint
  | actions | returned | announced | observers | definitions | finite | generation
deriving DecidableEq

/-- For a failed invocation issue one compile error at the macro call and emit no driver items. State the reason, without a panic or traceback. For argument errors explain the single quoted path relative to Cargo.toml. Require CARGO_MANIFEST_DIR next. Join the path to that directory using Rust Path::join (an absolute path replaces the base); no filename extension is required. Name the resolved file for every later error. Distinguish inability to read UTF-8 from inability to use its contents. Wording and operating-system details can vary.

Parse the whole file under the JSON restrictions before inspecting the vocabulary. Require numeric reglur version 1, then a types object so that forward references are known. Check rulebook and fingerprint strings, actions, returned, announced (null allowed), observers, then the definitions under types. Identify the failing field or name. Visit array entries in order with zero-based indices. Check name before inputs, field name before type, and observer name, shownAs, slow and view in that order. Require named references to exist. Check finite values before Rust generation. At generation reject an empty actions array and identify conflicting converted names. Empty observers are valid.

For example, rulebook!("absent",) fails on the comma before any file access. rulebook!(r#"rain"#) reads rain beside Cargo.toml. With {"reglur":1,"actions":[]} report missing types, not the empty action list. -/
@[rule "Report the first Rust macro problem: invocation, file access, JSON, vocabulary, then generation."]
def macroDiagnostic (problems : List MacroIssue) (first : Option MacroIssue) : Prop :=
  first = [MacroIssue.argument, .manifest, .read, .json, .version, .types, .rulebook,
    .fingerprint, .actions, .returned, .announced, .observers, .definitions, .finite,
    .generation].find? problems.contains

inductive GeneratorIssue where
  | multiple | root | unreadable | json | object | version | types | definitions
  | rulebook | fingerprint | actions | returned | announced | observers
  | reference | recordView | finite | methods | members | inputs
deriving DecidableEq

inductive GeneratorOutput where
  | ignored | source | error (file : String) (reason : GeneratorIssue)
deriving DecidableEq

def csharpOrder : List GeneratorIssue :=
  [.multiple, .root, .unreadable, .json, .object, .version, .types, .definitions,
   .rulebook, .fingerprint, .actions, .returned, .announced, .observers,
   .reference, .recordView, .finite, .methods, .members, .inputs]

def generatorResult (project : CSharpProject) (issues : List GeneratorIssue) : GeneratorOutput :=
  let files := project.additionalFiles.filter (·.toLower.endsWith ".rulebook.json")
  match files with
  | [] => .ignored
  | first :: rest =>
    let file := (first.splitToList fun c => c == '/' || c == '\\').getLast?.getD ""
    if !rest.isEmpty then .error file .multiple
    else if selectedNamespace project = .invalid then .error file .root
    else match csharpOrder.find? issues.contains with
      | some issue => .error file issue
      | none => .source

/-- Take the matching additional files in analyzer order. On failure report one REGLUR001 of severity Error at Location.None, naming the first matching file without its directory and explaining the first cause. Emit no source. On success emit one source; ignore projects with no match. Check file count and RootNamespace before diagnosing a missing text or invalid contents.

Parse all text as JSON, including ignored fields. Require unique decoded keys, paired surrogates, standard escapes and whitespace, signed 64-bit integers without leading zeros and at most 128 nested containers. Reject decimal fractions and exponents. Preserve arbitrary text in generated literals and comments: even a newline in a title, display name or fingerprint must not split a source line. Diagnostic wording is not fixed.

Lake: a file east/Lake.rulebook.json containing {"reglur":1,"types":{"Depth":{}}} gives REGLUR001 naming Lake.rulebook.json and the invalid definition Depth, before the missing rulebook title. -/
@[rule "Report only the first C# generator failure. Identify the vocabulary by file name and emit no partial source."]
def csharpDiagnostic (request : CSharpProject × List GeneratorIssue) (result : GeneratorOutput) : Prop :=
  result = generatorResult request.1 request.2

private def csharpShape := typeShape none

private def csharpFields (owner : Json) (key : String) : Bool :=
  (entries owner key).any fun items => items.all fun f =>
    (text f "name").isSome && csharpShape (f.getObjValD "type")

def csharpFileIssue (file : Json) : Option GeneratorIssue := Id.run do
  unless file.getObj?.isOk do return some .object
  if file.getObjValD "reglur" != toJson (1 : Nat) then return some .version
  let types := file.getObjValD "types"
  let .ok table := types.getObj? | return some .types
  for (_, entry) in table.toList do
    match entry.getObj?.toOption.map (·.toList) with
    | some [("record", _)] =>
      unless csharpFields entry "record" do return some .definitions
    | some [("choice", _)] =>
      unless (entries entry "choice").any (fun cases => cases.all fun c =>
          (text c "name").isSome && csharpFields c "fields") do return some .definitions
    | _ => return some .definitions
  if (text file "rulebook").isNone then return some .rulebook
  if (text file "fingerprint").isNone then return some .fingerprint
  let some actions := entries file "actions" | return some .actions
  unless actions.all (fun a => (text a "name").isSome && csharpFields a "inputs") do return some .actions
  let returned := file.getObjValD "returned"
  unless csharpShape returned do return some .returned
  let notices := file.getObjValD "announced"
  unless notices.isNull || csharpShape notices do return some .announced
  let some observers := entries file "observers" | return some .observers
  unless observers.all (fun o => (text o "name").isSome &&
      (text (o.getObjValD "view") "ref").isSome && csharpShape (o.getObjValD "view") &&
      (text o "shownAs").isSome && (o.getObjValD "slow").getBool?.isOk) do return some .observers
  unless actions.all (fun a => validFields (fun _ => true) types a "inputs") &&
      validDefinitions (fun _ => true) types &&
      observers.all (fun o => shape types (o.getObjValD "view")) &&
      shape types returned && (notices.isNull || shape types notices) do return some .reference
  unless observers.all (fun o => (text (o.getObjValD "view") "ref").any fun name =>
      ((types.getObjValD name).getObjVal? "record").isOk) do return some .recordView
  unless constructible types do return some .finite
  return none

/-- Check parsed JSON before converting any C# identifiers. Require an object of version 1. Read type definitions in file order before the rulebook title, fingerprint and interface. Accept empty actions and observers. Copy the fingerprint string. Ignore fixture metadata. Missing or null announced means silence. Check each name before its fields or inputs, and each field name before its type. For observers check name, a named view reference, shownAs text and Boolean slow, in order.

After reading every shape resolve references in action inputs, definition fields (type keys in ordinal UTF-16 order), observer views, returned and announced. Strip list and option wrappers. Report the first absent type by name. Then require every observer to see a record, then check finite values. Visit arrays in file order throughout. -/
@[rule "Read C# vocabulary shapes before resolving references. Check observer records and finite values before native names."]
def csharpVocabulary (file : Json) (issue : Option GeneratorIssue) : Prop :=
  issue = csharpFileIssue file

def rustFileIssue (file : Json) (nativeNamesValid : Bool) : Option MacroIssue := Id.run do
  if file.getObjValD "reglur" != toJson (1 : Nat) then return some .version
  let types := file.getObjValD "types"
  unless types.getObj?.isOk do return some .types
  if (text file "rulebook").isNone then return some .rulebook
  if (text file "fingerprint").isNone then return some .fingerprint
  let labelled := fun (xs : List Json) => xs.all fun x => (text x "name").isSome
  let some actions := entries file "actions" | return some .actions
  unless labelled actions && actions.all (fun a => validFields labelled types a "inputs") do
    return some .actions
  unless shape types (file.getObjValD "returned") do return some .returned
  let .ok notices := file.getObjVal? "announced" | return some .announced
  unless notices.isNull || shape types notices do return some .announced
  let some observers := entries file "observers" | return some .observers
  unless labelled observers && observers.all (fun o => (text o "shownAs").isSome &&
      (o.getObjValD "slow").getBool?.isOk && shape types (o.getObjValD "view")) do
    return some .observers
  unless validDefinitions labelled types do return some .definitions
  unless constructible types do return some .finite
  if actions.isEmpty || !nativeNamesValid then return some .generation
  return none

/-- Given parsed vocabulary JSON and the result of the Rust naming rules, identify the first failing part. A producer checks the fingerprint and requires record-valued observers. The macro copies the supplied fingerprint string, reads any supported view type and ignores extra metadata such as fixture. -/
@[rule "Read the entire vocabulary before rejecting an empty action list or an unusable Rust name."]
def rustVocabulary (input : Json × Bool) (issue : Option MacroIssue) : Prop :=
  issue = rustFileIssue input.1 input.2

structure RustImport where
  generated : RustModule
  parentsPublic : Bool
  requestedPath : String

/-- For a caller in a different crate, including a binary using its package's library, follow the direct path from the library root. A private enclosing module prevents this import. Ordinary explicit Rust re-exports can provide other paths. -/
@[rule "A direct import from another crate needs a generated item and a public path through every enclosing module."]
def directImport (request : RustImport) (available : Bool) : Prop :=
  available = (request.parentsPublic && (exportedPaths request.generated).contains request.requestedPath)

run_meta do
  addDocStringCore ``driverNamespace ("Select AdditionalFiles by the suffix .rulebook.json, ignoring ASCII case. Ignore other files. Without a match emit nothing. Two matches in one compilation would both declare Driver: reject them, even with different paths. Use separate projects for separate books.\n\n" ++
    "Use the effective build_property.RootNamespace visible to the analyzer. With the .NET SDK, omitting RootNamespace normally supplies the project name. An empty property or no analyzer setting supplies no prefix. Preserve each dot-separated C# identifier exactly, including an explicit @ escape. Require the C# identifier rules above for each unescaped part and require @ for a reserved keyword. Reject empty parts or invalid names before emitting source. Do not repair them. Report REGLUR001 for an invalid root or multiple files. Even North.Rulebook becomes North.Rulebook.Rulebook.\n\n" ++
    "The generated Driver and vocabulary types are internal to the compilation. Derive from Driver in that project. Driver.Fingerprint is the vocabulary fingerprint as a public const string. The factory parameter type is Reglur.Driver.Run from the runtime. Neither the file name, the Lean namespace nor the rulebook title selects a namespace. Weir: write the vocabulary to water.rulebook.json, and set RootNamespace to North.Water in Basin.csproj.\n\n```lean\n" ++
    (include_str "../cleanroom/drivers/Weir.lean").trimAscii.toString ++
    "\n```\n\n```csharp\n" ++ (include_str "../cleanroom/drivers/Weir.cs").trimAscii.toString ++ "\n```")
  addDocStringCore ``moduleExports ("Use a single string literal for the path relative to the Cargo manifest. Regenerate when the vocabulary changes. The invocation can be at crate root or inside a module. It adds no enclosing module and does not change the visibility of its parents. Use public parents for access from another crate. Separate modules may contain identical names. The path here consists of the caller's crate name and any enclosing modules; compare exports as a set.\n\n" ++
    "FINGERPRINT is a public const &str equal to the vocabulary fingerprint. For D: Driver, session(driver: D) takes ownership and returns impl reglur_driver::Session. serve(start: impl FnMut(&reglur_driver::Run) -> D) returns std::process::ExitCode. The macro does not re-export runtime items. Import Run, Session, Json, Performed and Sighting from reglur_driver. An identically named vocabulary type belongs to the generated module.\n\n" ++
    "Session::perform(&mut self, action: &Json, thorough: bool, limit: Option<std::time::Duration>) -> Result<Performed, String> takes the action itself without the protocol envelope. Pass the limit to Driver before decoding the action. Reject an unknown or malformed action without dispatch. On success return the same returned: Json, announced: Vec<Json> and sightings: Vec<Sighting> as for one served step. Each sighting has observer: String and view: Json.\n\n" ++
    "Weir: in the river library use this module. The binary imports its API and calls a session directly before starting the host.\n\n```rust\npub mod north {\n    reglur_driver::rulebook!(\"water.rulebook.json\");\n}\n```\n\n```rust\n" ++
    (include_str "../cleanroom/drivers/Weir.rs").trimAscii.toString ++ "\n```")

def objectMembers := ["Equals", "ReferenceEquals", "GetHashCode", "GetType", "ToString",
  "MemberwiseClone", "Finalize"]

def hostMembers (target : Target) (notices : Bool) : List String :=
  match target with
    | .csharp => ["Driver", "Serve", "Fingerprint", "Cancellation", "BindAction", "TakeAnnounced",
        "AskObservers"] ++ objectMembers ++ if notices then ["Announce"] else []
    | .rust => (if notices then ["announced"] else []) ++ ["limit"]

structure MethodSet where
  target : Target
  notices : Bool
  names : List String

@[rule "An action, fixture or observer cannot hide another driver method or a reserved host member."]
def availableMethods (input : MethodSet) (accepted : Bool) : Prop :=
  let generated := input.names.map (identifier input.target .method)
  accepted = (input.names.all (fun n => validName ⟨input.target, .method, n⟩) &&
    decide (generated ++ hostMembers input.target input.notices).Nodup)

inductive CSharpScope where
  | methods (notices : Bool)
  | fields (owner : String)
  | inputs
  | cases (owner : String) (plain : Bool)

inductive CSharpNameIssue where
  | invalid (original : String)
  | reserved (member : String)
  | duplicate (member : String)
deriving DecidableEq

private def recordReserved (owner : String) :=
  [owner, "Clone", "EqualityContract", "PrintMembers", "Deconstruct"] ++ objectMembers

def csharpScopeIssue (scope : CSharpScope) (names : List String) : Option CSharpNameIssue := Id.run do
  let (role, reserved, immediate) := match scope with
    | .methods notices => (NameUse.method, hostMembers .csharp notices, true)
    | .inputs => (.input, [], false)
    | .fields owner => (.field, recordReserved owner, false)
    | .cases .. => (.variant, [], true)
  let mut seen := []
  let mut repeated := none
  for original in names do
    unless validName ⟨.csharp,role,original⟩ do return some (.invalid original)
    let stem := identifier .csharp role original
    let member := match scope with
      | .cases owner false => if stem == owner then stem ++ "Case" else stem
      | _ => stem
    if reserved.contains member then return some (.reserved member)
    if seen.contains member then
      if immediate then return some (.duplicate member)
      if repeated.isNone then repeated := some (CSharpNameIssue.duplicate member)
    seen := member :: seen
  return repeated

/-- Check action then observer methods as one list. For each check spelling, reservation and collision immediately. Next finish each type in ordinal UTF-16 key order: reserve Driver, Codec and var, check the type identifier, then its members. Check choice tags for spelling and collisions as you go, applying the Case suffix only for mixed choices. After all tags pass, visit each mixed case as a nested record: check its name against reserved record members, then its fields. For record fields check spelling and reservation together, delaying duplicates until all names pass. Check action input lists last, in action order, checking all spellings before duplicates. -/
@[rule "In C# check method and case collisions immediately. Check all field or input spellings before reporting a duplicate."]
def csharpScope (request : CSharpScope × List String) (issue : Option CSharpNameIssue) : Prop :=
  issue = csharpScopeIssue request.1 request.2

inductive RustNameIssue where
  | invalid (original : String)
  | collision (earlier later converted : String)
  | driverType
  | noActions
deriving DecidableEq

def scopeIssue (role : NameUse) (names : List String) (reserved : List String := []) :
    Option RustNameIssue := Id.run do
  if let some bad := names.find? (fun n => !validName ⟨.rust, role, n⟩) then
    return some (.invalid bad)
  let mut seen : List (String × String) := []
  for original in names ++ reserved do
    let converted := identifier .rust role original
    if let some earlier := seen.lookup converted then
      return some (.collision earlier original converted)
    seen := (converted, original) :: seen
  return none

/-- In one scope, check spelling from left to right, including the converted stem. Only if every spelling is legal, compare final Rust identifiers in order. Report the first repeated identifier, naming both original spellings and the shared Rust name. For example, loadBatch, load_batch, bad-name fails at bad-name. Without that last entry the collision is load_batch. -/
@[rule "An invalid spelling takes precedence over a collision in the same Rust scope."]
def rustScope (input : NameUse × List String) (issue : Option RustNameIssue) : Prop :=
  issue = scopeIssue input.1 input.2

inductive NativeMembers where
  | record (fields : List String)
  | choice (cases : List (String × List String))

structure NativeNames where
  types : List (String × NativeMembers)
  actions : List (String × List String)
  observers : List String
  notices : Bool

private def ordinalKey (name : String) : List Nat :=
  name.toList.flatMap fun c =>
    let n := c.toNat
    if n < 65536 then [n]
    else [0xd800 + (n - 65536) / 1024, 0xdc00 + (n - 65536) % 1024]

def firstCSharpNameIssue (book : NativeNames) : Option CSharpNameIssue := Id.run do
  let methods := book.actions.map Prod.fst ++ book.observers
  if let some issue := csharpScopeIssue (.methods book.notices) methods then return some issue
  for (owner, members) in book.types.mergeSort (fun a b => decide (ordinalKey a.1 ≤ ordinalKey b.1)) do
    if ["Driver", "Codec", "var"].contains owner then return some (.reserved owner)
    unless validName ⟨.csharp, .typeName, owner⟩ do return some (.invalid owner)
    match members with
    | .record fields =>
      if let some issue := csharpScopeIssue (.fields owner) fields then return some issue
    | .choice cases =>
      let plain := cases.all (·.2.isEmpty)
      if let some issue := csharpScopeIssue (.cases owner plain) (cases.map Prod.fst) then
        return some issue
      unless plain do
        for (tag, fields) in cases do
          let stem := identifier .csharp .variant tag
          let member := if stem == owner then stem ++ "Case" else stem
          if (recordReserved owner).contains member then return some (.reserved member)
          if let some issue := csharpScopeIssue (.fields member) fields then return some issue
  for (_, inputs) in book.actions do
    if let some issue := csharpScopeIssue .inputs inputs then return some issue
  return none

/-- In Lake, a method named serve takes precedence over any bad field name. With valid methods, a bad field in Area takes precedence over one in Zone even if Zone came first in the file. A mixed choice must have distinct final case names before any payload is checked. -/
@[rule "Check C# methods first, then each type in ordinal name order, then action inputs."]
def csharpNaming (book : NativeNames) (issue : Option CSharpNameIssue) : Prop :=
  issue = firstCSharpNameIssue book

def firstRustNameIssue (book : NativeNames) : Option RustNameIssue := Id.run do
  let types := book.types.map Prod.fst
  if let some issue := scopeIssue .typeName types then return some issue
  if types.contains "Driver" then return some .driverType
  for (_, members) in book.types do
    match members with
    | .record names =>
      if let some issue := scopeIssue .field names then return some issue
    | .choice cases =>
      if let some issue := scopeIssue .variant (cases.map Prod.fst) then return some issue
      for (_, names) in cases do
        if let some issue := scopeIssue .field names then return some issue
  let methods := book.actions.map Prod.fst ++ book.observers
  if let some issue := scopeIssue .method methods (hostMembers .rust book.notices) then
    return some issue
  for (_, inputs) in book.actions do
    if let some issue := scopeIssue .input inputs then return some issue
  return if book.actions.isEmpty then some .noActions else none

/-- After checking vocabulary structure and finite values, keep type keys in the order written in the JSON file. Keep every array in order. Check type names together, then the reserved type Driver. Finish one type before visiting the next. Check all cases of a choice before any case fields. Each record, each case payload and each action input list has its own field scope.

For methods use actions (including fixtures), then observer code names, then announced if notices are possible, then limit. Thus an action named limit does not conceal a collision between two other actions. Check inputs only after all methods. Report an empty action list last.

In Rainfall, if Zone has field bad-z and Area has field bad-a, listing Zone first gives bad-z even though Area sorts first. Fix both fields before an observer named bad-observer can be the first error. -/
@[rule "Finish each Rust naming scope before the next: types, their members, driver methods, then action inputs."]
def rustNaming (book : NativeNames) (issue : Option RustNameIssue) : Prop :=
  issue = firstRustNameIssue book

#guard identifier .rust .method "Match" == "r#match"
#guard identifier .rust .variant "self" == "Self_"
#guard identifier .csharp .input "class" == "@class"
#guard identifier .csharp .field "class" == "Class"

@[rule "The driver generator adapts the method name. Keep the original action name or observer display name in messages."]
def driverNames (member : Member) (methodAndWire : String × String) : Prop :=
  methodAndWire = (identifier member.target .method member.name, member.shownAs.getD member.name)

run_meta do
  addDocStringCore ``unicodeName ("Use Unicode 15.1. Take the decoded identifier from Lean: «港» names 港. Lean quotation marks are syntax. Preserve the exact scalar sequence in the vocabulary and JSON. Do not normalize wire keys or impose native identifier restrictions on display names or data. Reject invalid names in the target generator, not at rulebook assembly.\n\n" ++
    "Check the original and the converted stem before adding keyword escapes. Both must be in NFC. Reject rather than repair decomposed spellings. Start with underscore or an XID_Start character of category L or Nl. Continue with these or XID_Continue characters of category Nd, Mn or Mc. C# only accepts characters through U+FFFF. Rust also accepts supplementary characters. Neither accepts format controls, subscript digits or emoji. Rust rejects a lone underscore.\n\n" ++
    "Use full, unconditional Unicode case mappings on each scalar independently. No locale, case folding or final-sigma context. PascalCase uppercases the first scalar of each nonempty underscore-separated part, even if it expands: ßeta becomes SSeta. For snake_case use Uppercase, Lowercase and decimal digit (Nd) on the original neighbours to detect the same boundaries as in ASCII. Lowercase every scalar: ΣΟΣ becomes σοσ and İ becomes i followed by U+0307. Uncased letters such as 港 leave word boundaries unchanged.\n\n" ++
    "Compare final names exactly within their scope. For example, Þing and þing collide in both languages; ßeta and sSeta collide as C# methods only. Harbour uses the literal keys γραμμήID and 港.\n\n```lean\n" ++
    (include_str "../cleanroom/drivers/Harbour.lean").trimAscii.toString ++
    "\n```\n\nC#: SkráFerð receives a Ferð.\n\n```csharp\n" ++ (include_str "../cleanroom/drivers/Harbour.cs").trimAscii.toString ++
    "\n```\n\nRust: skrá_ferð receives a Ferð.\n\n```rust\n" ++ (include_str "../cleanroom/drivers/Harbour.rs").trimAscii.toString ++ "\n```")
  addDocStringCore ``escaping ("Preserve type names and C# input names. Apply PascalCase to cases in both languages and to C# methods and properties. Use snake_case for Rust methods, fields and inputs. Compare keywords case-sensitively. Apply the same escape to every declaration and use, including references inside containers. Neither an escape nor a suffix changes a wire key, case tag or observer display name.\n\n" ++
    "Prefix these C# keywords with @: " ++ String.intercalate ", " csharpKeywords ++
    ". Also prefix record, file, required and scoped when naming a type. Leave contextual input names such as async unchanged.\n\n" ++
    "Prefix these Rust keywords with r#: " ++ String.intercalate ", " rustKeywords ++
    ". Instead append one underscore for self, Self, super and crate. Thus self as a method becomes self_, but as a variant it becomes Self_.\n\n" ++
    "Lean quotes such as «match» let the author use a keyword as a name. Preserve the identifier when generating Lean constructors, binders and step functions. The quotation marks are syntax, not part of the name. Indexing: match receives class, type and event. An observer named async reports last match.\n\n```lean\n" ++
    (include_str "../cleanroom/drivers/Indexing.lean").trimAscii.toString ++
    "\n```\n\nC#:\n\n```csharp\n" ++ (include_str "../cleanroom/drivers/Indexing.cs").trimAscii.toString ++
    "\n```\n\nRust:\n\n```rust\n" ++ (include_str "../cleanroom/drivers/Indexing.rs").trimAscii.toString ++ "\n```")
  addDocStringCore ``availableMethods ("Validate the converted identifier before escaping it. For ASCII require a letter or underscore first, then only letters, digits or underscores. Rust rejects a lone underscore. Reject empty names, punctuation, pre-escaped names and leading digits. Report a generator error before compiling invalid source.\n\n" ++
    "Check the final names within each scope: all types, all methods together, inputs of one method, cases of one choice and fields of one record or case. Reject duplicates even with different signatures. For example, Rust self and self_ both become self_. Never number a collision. Check C# cases again after adding Case. Do not compare display names with method names.\n\n" ++
    "Reserve Driver as a type in both languages. In C# also reserve Codec and var as types: even @var would hide local type inference. Input names occupy a different scope. In Rust a vocabulary type may be named bool, i32, u32 or str. Keep built-in types distinct by qualifying them with ::std::primitive, just as library types such as String and Option must not be hidden by vocabulary names.\n\nReserve these C# methods: " ++
    String.intercalate ", " (hostMembers .csharp false) ++
    ". Reserve limit in Rust. When notices are possible also reserve Announce in C# and announced in Rust. A C# property cannot have its containing record's name. For properties and nested cases also reserve Clone, EqualityContract, PrintMembers, Deconstruct and the object members " ++
    String.intercalate ", " objectMembers ++ ".\n\nSchema: the same keyword names a type and an input. These are separate scopes.\n\n```lean\n" ++
    (include_str "../cleanroom/drivers/Schema.lean").trimAscii.toString ++
    "\n```\n\nC#:\n\n```csharp\n" ++ (include_str "../cleanroom/drivers/Schema.cs").trimAscii.toString ++
    "\n```\n\nRust:\n\n```rust\n" ++ (include_str "../cleanroom/drivers/Schema.rs").trimAscii.toString ++ "\n```")
  addDocStringCore ``driverNames ("Generate methods from name, never from shownAs. The runner writes the same vocabulary and sends the same requests to every language. Only the driver maps them to native calls. For observers report shownAs in sightings. Keep input keys, choice tags and record keys unchanged on the wire. Reject two methods with the same generated name rather than merging their requests.\n\n" ++
    "For ordinary ASCII identifiers, C# removes underscores and capitalizes the first letter of each nonempty part. Keep the rest, including capitals. Rust keeps underscores and lowercases letters. Insert an underscore before a capital after a lowercase letter or digit, and before the last capital of a run when a lowercase letter follows. Apply Rust keyword escaping after this conversion.\n\n" ++
    "Generate actions and fixtures in order, then observers. C# uses protected abstract methods on Driver. Keep the input names, escaping reserved words with @. Rust uses methods on the Driver trait with &mut self, followed by owned snake_case inputs. Use vocabulary order and the common response type. An observer takes no inputs and returns its view. When notices are possible C# supplies Announce and Rust requires announced returning a Vec of notices since the previous call, oldest first.\n\n" ++
    "Parcel: load_batch calls LoadBatch or load_batch. readHTTPCode calls ReadHTTPCode or read_http_code. rack2View calls Rack2View or rack2_view and reports second rack.\n\n```lean\n" ++
    (include_str "../cleanroom/drivers/Parcel.lean").trimAscii.toString ++
    "\n```\n\nArchive: URLLine calls URLLine or url_line. The file names and optional item cross the boundary as values.\n\n```lean\n" ++
    (include_str "../cleanroom/drivers/Archive.lean").trimAscii.toString ++ "\n```")

#guard methodStem .csharp "load_batch" == "LoadBatch"
#guard methodStem .rust "readHTTPCode" == "read_http_code"
#guard methodStem .rust "scan2DLabel" == "scan2_d_label"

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
