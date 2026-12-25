import Reglur.Html.Book
import Reglur.Reading.Fields

namespace Reglur.Reader
open Lean

/-- A column follows one declared identity within one observer's collection. -/
structure Column where
  observer : String
  collection : Option String
  entity : Json
  key : Json
  first : Json
  states : Array Json
  formats : Array Json

def columns (b : Book) (steps : Array Json) : Array Column := Id.run do
  let mut result := #[]
  let mut seen : Std.HashSet String := {}
  for step in steps do
    if field step "setup" == .bool true then continue
    for view in entries step "views" do
      for side in ["before", "after"] do
        for (collection, rows) in Reading.observedCollections (field view side) do
          if rows.isEmpty then continue
          let #[e] :=
              (b.items "entity").filter (fun x =>
                rows.all fun row =>
                  (entries x "fields").all fun f => (row.getObjVal? (text f "name")).isOk)
            | continue
          let keys := rows.map (field · (text e "key"))
          if keys.toList.eraseDups.length != keys.size then continue
          let belongs := fun x => field x "entity" == field e "id"
          let states := (b.items "lifecycle").filter belongs
          let formats := (entries b.data "fieldReadings").filter belongs
          for row in rows, key in keys do
            if states.isEmpty && (field key "$handle").isNull then continue
            let id := (Json.arr #[field view "name", toJson collection, field e "id", key]).compress
            if seen.contains id then continue
            seen := seen.insert id
            result := result.push (Column.mk (text view "name") collection e key row states formats)
  return result

private def literal (s : String) := html%{<span class="literal-value">{s}</span>}

def Column.heading (c : Column) : Html :=
  let names :=
    (entries c.entity "fields").filter fun f =>
      text f "type" == "String" && field f "name" != field c.entity "key"
  let name :=
    match names with
    | #[f] => text c.first (text f "name")
    | _ => label (text c.entity "name")
  let handle := field c.key "$handle"
  let key := if handle.isNull then c.key else field handle "index"
  html%{<th class="track">{name} · {literal key.compress}</th>}

def Column.cell (c : Column) (step : Json) (opening : Bool) : Html := Id.run do
  let some view := (entries step "views").find? (text · "name" == c.observer)
    | return .empty
  let lookup := fun side =>
    let snapshot := field view side
    let rows := c.collection.map (entries snapshot) |>.getD (array snapshot)
    rows.find? (field · (text c.entity "key") == c.key)
  let before := lookup "before"
  let after := if opening then before else lookup "after"
  let some row := after
    | return if before.isSome then .text "Removed" else .empty
  let mut lines := #[]
  if !opening && before.isNone then lines := lines.push (Html.text "Added")
  for f in entries c.entity "fields" do
    let name := text f "name"
    let state := c.states.find? (text · "field" == name)
    let format := c.formats.find? (text · "field" == name)
    let display := fun v =>
      let formatted := field (field (format.getD .null) "values") v.compress
      literal <|
        if !formatted.isNull then
          str formatted
        else if v.getStr?.isOk && text f "type" != "String" then
          label (str v)
        else
          v.compress
    let now := field row name
    let old := field (before.getD .null) name
    if opening || before.isNone then
      if format.isSome || state.any (field · "initial" != now) then
        lines := lines.push (display now)
    else if old == now then
      if format.isSome then lines := lines.push (display now)
    else if state.isSome then
      lines := lines.push html%{<em><s>{display old}</s> {display now}</em>}
    else
      let caption := if format.isSome then Html.empty else html%{<small>{label name}</small>}
      lines := lines.push html%{{caption}<s>{display old}</s> <b>{display now}</b>}
  return .ofList (lines.toList.intersperse html%{<br/>})

end Reglur.Reader
