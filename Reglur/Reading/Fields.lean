import Lean

/-!
Evaluate the author's field formatters once per observed value. The
observation itself remains exact JSON for comparison and inspection.
-/
namespace Reglur.Reading

open Lean

structure FieldReading where
  entity : String
  field : String
  values : Json
deriving ToJson

/-- A collection belongs to a field or is the whole observation. -/
def observedCollections : Json → List (Option String × Array Json)
  | .arr rows => [(none, rows)]
  | .obj fields =>
    fields.toList.filterMap fun (name, value) => do return (some name, ← value.getArr?.toOption)
  | _ => []

private def observations (examples : List Json) : Array Json := Id.run do
  let mut records := #[]
  for ex in examples do
    let .arr steps := ex.getObjValD "steps"
      | continue
    for step in steps do
      let .arr views := step.getObjValD "views"
        | continue
      for view in views do
        for side in ["before", "after"] do
          for (_, rows) in observedCollections (view.getObjValD side) do
            records := records ++ rows
  return records

def fieldReadings
    (formats : List (Name × (Nat → String))) (catalog : Array Json) (examples : List Json)
    : List FieldReading := Id.run do
  if formats.isEmpty then return []
  let rows := observations examples
  let mut result := []
  for item in catalog do
    unless item.getObjValD "kind" == .str "entity" do
      continue
    let .str entity := item.getObjValD "id"
      | continue
    let .arr fields := item.getObjValD "fields"
      | continue
    let names := fields.filterMap fun f => (f.getObjValAs? String "name").toOption
    for field in names do
      let some (_, formatValue) :=
          formats.find? (fun (name, _) =>
            name.getPrefix.toString == entity && name.getString! == field)
        | continue
      let mut values := Json.mkObj []
      for row in rows do
        unless names.all (row.getObjVal? · |>.isOk) do
          continue
        let .ok n := (row.getObjValD field).getNat?
          | continue
        let key := toString n
        unless (values.getObjVal? key).isOk do
          values := values.setObjVal! key (formatValue n)
      result := FieldReading.mk entity field values :: result
  return result.reverse

end Reglur.Reading
