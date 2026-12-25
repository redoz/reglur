import Lean.Data.Json
import Lean.Elab.Deriving.FromToJson

namespace Reglur.Vocabulary

open Lean

inductive ValueType where
  | nat
  | int
  | string
  | bool
  | list (item : ValueType)
  | option (item : ValueType)
  | handle (kind : String)
  | ref (name : String)
deriving Inhabited

private def encodeType : ValueType → Json
  | .nat => "nat"
  | .int => "int"
  | .string => "string"
  | .bool => "bool"
  | .list item => Json.mkObj [("list", encodeType item)]
  | .option item => Json.mkObj [("option", encodeType item)]
  | .handle kind => Json.mkObj [("handle", kind)]
  | .ref name => Json.mkObj [("ref", name)]

instance : ToJson ValueType := ⟨encodeType⟩

structure Field where
  name : String
  type : ValueType
deriving ToJson

structure Constructor where
  name : String
  fields : Array Field
deriving ToJson

inductive Definition where
  | record (fields : Array Field)
  | choice (cases : Array Constructor)

instance : ToJson Definition where
  toJson
    | .record fields => Json.mkObj [("record", toJson fields)]
    | .choice cases => Json.mkObj [("choice", toJson cases)]

-- A list or option already has a finite value, even in a recursive type.
def Definition.dependencies (definition : Definition) : Array (Array String) :=
  let alternatives : Array (Array Field) :=
    match definition with
    | .record fields => #[fields]
    | .choice cases => cases.map Constructor.fields
  alternatives.map fun fields =>
    fields.filterMap fun field =>
      match field.type with
      | .ref name => some name
      | _ => none

structure Action where
  name : String
  inputs : Array Field
  fixture : Bool

instance : ToJson Action where
  toJson action :=
    let data := Json.mkObj [("name", action.name), ("inputs", toJson action.inputs)]
    if action.fixture then data.setObjVal! "fixture" true else data

structure Observer where
  name : String
  shownAs : String
  slow : Bool
  view : String

instance : ToJson Observer where
  toJson observer :=
    Json.mkObj [
      ("name", observer.name),
      ("shownAs", observer.shownAs),
      ("slow", observer.slow),
      ("view", toJson (ValueType.ref observer.view))
    ]

structure Contract where
  rulebook : String
  actions : Array Action
  returned : ValueType
  announced : Option ValueType
  observers : Array Observer
  types : Array (String × Definition)

instance : ToJson Contract where
  toJson contract :=
    let types := contract.types.toList.map fun (name, definition) => (name, toJson definition)
    let data :=
      Json.mkObj [
        ("reglur", (1 : Nat)),
        ("rulebook", contract.rulebook),
        ("actions", toJson contract.actions),
        ("returned", toJson contract.returned),
        ("announced", toJson contract.announced),
        ("observers", toJson contract.observers),
        ("types", Json.mkObj types)
      ]
    data.setObjVal! "fingerprint" (toString (hash data.compress))

end Reglur.Vocabulary
