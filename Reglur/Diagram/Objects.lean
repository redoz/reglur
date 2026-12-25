import Reglur.Diagram.Canvas
import Reglur.Reading.Objects
import Reglur.Reading.Fields
import Reglur.Reading.Model

/-!
One observer, one step and one declared relationship per drawing.
Group the sources by target so links never cross.
-/
namespace Reglur.Diagram

open Lean Reading

private structure Resource where
  title : String
  attributes : List String

private structure Group where
  target : String
  resources : List Resource

private def records (snapshot : Json) (field key : String) : Option (List (Json × Json)) := do
  let .arr rows := snapshot.getObjValD field
    | none
  let pairs ←
    rows.toList.mapM fun row => do
      let id := row.getObjValD key
      guard (id.getStr?.isOk || id.getNat?.isOk)
      return (id, row)
  guard ((pairs.map Prod.fst).eraseDups.length == pairs.length)
  return pairs

private def resource (p : ObjectProjection) (formats : List FieldReading) (id row : Json)
    : Option Resource := do
  let title := p.source ++ " " ++ id.compress
  let states ←
    p.states.mapM fun field => do
      let .str value := row.getObjValD field
        | none
      return (words (.mkSimple field)).capitalize ++ ": " ++ words (.mkSimple value)
  let displayed :=
    formats.filterMap fun f => do
      let key := (row.getObjValD f.field).compress
      let .str value := f.values.getObjValD key
        | none
      return (words (.mkSimple f.field)).capitalize ++ ": " ++ value
  let attributes := states ++ displayed
  guard (title.length ≤ 21 && attributes.length ≤ 2 && attributes.all (·.length ≤ 25))
  return { title, attributes }

private def groups (p : ObjectProjection) (formats : List FieldReading) (snapshot : Json)
    : Option (List Group) := do
  let sources ← records snapshot p.sources p.sourceKey
  let targets ← records snapshot p.targets p.targetKey
  guard (!sources.isEmpty && sources.length ≤ 4)
  let mut result := []
  for (key, _) in targets do
    let rows := sources.filter fun (_, row) => row.getObjValD p.foreignKey == key
    if rows.isEmpty then continue
    let title := p.target ++ " " ++ key.compress
    guard (title.length ≤ 21)
    let resources ← rows.mapM fun (id, row) => resource p formats id row
    result := Group.mk title resources :: result
  guard ((result.flatMap Group.resources).length == sources.length)
  return result.reverse

private def drawResource (item : Resource) (y center : Nat) : String :=
  let lines := item.attributes.zipIdx.map fun (s, i) => text 131 (y + 11 + 21 * i) s "attribute" 15
  let card :=
    if lines.isEmpty then
      heading 12 (y - 25) 238 50 item.title
    else
      cardBody 12 (y - 10) 238 55 ++ heading 12 (y - 45) 238 35 item.title ++ String.join lines
  s!"<path d=\"M250 {y} C336 {y} 336 {center} 422 {center}\"/>" ++ card

private def draw (items : List Group) : String := Id.run do
  let mut offset := 0
  let mut body := ""
  for group in items do
    let height := group.resources.length * 116
    let center := offset + height / 2
    for item in group.resources, i in [:group.resources.length] do
      body := body ++ drawResource item (offset + 58 + i * 116) center
    body := body ++ heading 422 (center - 25) 238 50 group.target
    offset := offset + height
  return canvas 672 offset body

def objectDiagram (p : ObjectProjection) (view : Json) (formats : List FieldReading := [])
    : Option Json := do
  guard (view.getObjValD "name" == .str p.observer)
  let items ← groups p (formats.filter (·.entity == p.sourceId)) (view.getObjValD "after")
  let links := items.flatMap fun group => group.resources.map fun item => (item.title, group.target)
  let descriptions :=
    items.flatMap fun group =>
      group.resources.map fun item =>
        item.title ++ " (" ++ String.intercalate ", " item.attributes ++ ") → " ++ group.target
  return Json.mkObj [
    ("observer", p.observer), ("relationship", p.relationship),
    ("links", toJson links), ("description", String.intercalate "; " descriptions),
    ("svg", draw items)
  ]

def objectDiagrams (entries : Array Json) (examples : List Json) (formats : List FieldReading)
    : List Json := Id.run do
  let projections :=
    entries.toList.flatMap fun entry =>
      (entry.getObjValAs? (List ObjectProjection) "objectViews").toOption.getD []
  if projections.isEmpty then return []
  let mut figures := []
  for (ex, i) in examples.zipIdx do
    let .arr steps := ex.getObjValD "steps"
      | continue
    for (step, j) in steps.toList.zipIdx do
      let .arr views := step.getObjValD "views"
        | continue
      for view in views do
        for projection in projections do
          let some figure := objectDiagram projection view formats
            | continue
          figures :=
            ((figure.setObjVal! "example" (toJson (i + 1))).setObjVal! "step" (toJson (j + 1)))
              :: figures
  return figures.reverse

end Reglur.Diagram
