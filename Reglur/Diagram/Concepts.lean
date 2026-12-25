import Reglur.Diagram.Canvas
import Reglur.Reading.Model

/-! A concept map of the declared relationships. Arrange sources before
targets, keeping parallel relationships in separate lanes. A graph that
doesn't fit the reading column keeps its complete textual description. -/
namespace Reglur.Diagram.Concepts
open Lean

structure Link where
  source : String
  relationship : String
  target : String
deriving ToJson

private def caption (id : String) : String :=
  Reading.words (Name.mkSimple ((id.splitOn ".").getLast?.getD id))

private def uniqueCaption (ids : List String) (id : String) : String :=
  let short := caption id
  if ids.any (fun other => other != id && caption other == short) then id else short

private def label (ids : List String) (id : String) : String :=
  let name := uniqueCaption ids id
  if name == id && id.contains "." then id else name.capitalize

private structure Node where
  id : String
  x : Nat
  y : Nat
  halfWidth : Nat := 123

private def layout (ids : List String) (links : List Link) : Option (List Node) := do
  let mut remaining := ids
  let mut rows := []
  while !remaining.isEmpty do
    let (row, rest) := remaining.partition fun id =>
      !links.any (fun l => l.target == id && remaining.contains l.source)
    guard (!row.isEmpty && row.length ≤ 2 && rows.length < 6)
    rows := rows ++ [row]
    remaining := rest
  let single := rows.all (·.length == 1)
  let mut nodes : List Node := []
  for (row, i) in rows.zipIdx do
    let parentX := fun id =>
      let parent := nodes.reverse.find? fun n => links.any (fun l => l.source == n.id && l.target == id)
      (parent.map (·.x)).getD 320
    let ordered := row.mergeSort (fun a b => parentX a ≤ parentX b)
    for (id, j) in ordered.zipIdx do
      let x := if single then 320 else if row.length == 1 then parentX id
        else 160 + j * 320
      nodes := nodes ++ [{ id, x, y := 60 + 134 * i }]
  -- Fold a short final pair into the spare column.
  if let last :: previous :: rest := nodes.reverse then
    let tailLinks := links.filter (·.target == last.id)
    if let [edge] := tailLinks then
      if !single && previous.x == 160 && last.x == 160 && edge.source == previous.id &&
          rest.all (·.y < previous.y) && (caption edge.relationship).length ≤ 12 &&
          [previous, last].all (fun n => (label ids n.id).length ≤ 18) then
        return rest.reverse ++ [{ previous with halfWidth := 102 },
          { last with x := 480, y := previous.y, halfWidth := 102 }]
  return nodes

private def box (x y w h : Nat) (kind fill : String) :=
  s!"<rect class=\"{kind}\" x=\"{x}\" y=\"{y}\" width=\"{w}\" height=\"{h}\" rx=\"5\" fill=\"{fill}\"/>"

-- A boundary encloses exactly the collections of one declared snapshot.
-- Prefer the larger snapshot if two share a collection.
private def boundaries (nodes : List Node) (entities : List Json) : String := Id.run do
  let snapshots := entities.map fun e =>
    ((e.getObjValAs? String "id").toOption.getD "",
     (e.getObjValAs? (List String) "snapshots").toOption.getD [])
  let names := (snapshots.flatMap Prod.snd).eraseDups.mergeSort
  let members := fun name => nodes.filter fun n => ((snapshots.lookup n.id).getD []).contains name
  let mut taken := []
  let mut result := ""
  for name in names.mergeSort (fun a b => (members a).length ≥ (members b).length) do
    let group := members name
    if group.length < 2 || group.any (fun n => taken.contains n.id) then continue
    if group.length != snapshots.countP (fun e => e.2.contains name) then continue
    let left := group.foldl (fun x n => min x n.x) 640
    let right := group.foldl (fun x n => max x n.x) 0
    let top := group.foldl (fun y n => min y n.y) 1000
    let bottom := group.foldl (fun y n => max y n.y) 0
    if nodes.any (fun n => left ≤ n.x && n.x ≤ right && top ≤ n.y && n.y ≤ bottom &&
        !(group.any (·.id == n.id))) then continue
    let title := label names name
    if title.length > 26 then continue
    taken := taken ++ group.map (·.id)
    let above := top == 60
    result := result ++ box (left-152) (top - if above then 58 else 38)
      (right-left+304) (bottom-top+96) "snapshot" "#f5f2fb" ++
      text ((left+right)/2) (if above then top-34 else bottom+46) title "snapshot-title" 16
  return result

private def draw (ids : List String) (links : List Link) (names : List String) (entities : List Json) : Option String := do
  let nodes ← layout ids links
  let mut drawing := boundaries nodes entities
  let mut lanes := []
  let mut bypasses := 0
  let mut branches := []
  for ((link, name), i) in (links.zip names).zipIdx do
    let some a := nodes.find? (·.id == link.source) | none
    let some b := nodes.find? (·.id == link.target) | none
    let parallel := links.filter (fun l => l.source == a.id && l.target == b.id)
    guard (parallel.length ≤ 2 && name.length ≤ (if parallel.length == 2 then 14 else 26))
    let first := parallel.head?.any (·.relationship == link.relationship)
    let offset := if parallel.length == 1 then 72 else if first then 0 else 144
    let x := b.x + offset - 72
    let y := b.y - 53
    let (path, cx, cy) ← if b.y == a.y then do
        pure (s!"M{a.x+a.halfWidth} {a.y} H{b.x-b.halfWidth-1} m-8 -5 l8 5 -8 5", (a.x+b.x)/2, a.y-17)
      else if b.y == a.y + 134 then do
        guard (!lanes.contains (x,y))
        lanes := (x,y) :: lanes
        if a.x != b.x then
          guard (parallel.length == 1 && !branches.contains a.y)
          branches := a.y :: branches
        let start := if a.x == b.x then x else if a.x < b.x then a.x+88 else a.x-88
        let bend := a.y + 48
        pure (s!"M{start} {a.y+23} C{start} {bend} {x} {bend} {x} {y-10} V{b.y-24} m-5 -8 l5 8 5 -8", x, y)
      else do
        -- Skip an intermediate rank only when both outside lanes are clear.
        guard (nodes.all (·.x == 320) && bypasses < 2 && name.length ≤ 16)
        let left := bypasses == 0
        bypasses := bypasses + 1
        let side := if left then 196 else 444
        let rail := if left then 92 else 548
        let tip := if left then "m-8 -5 l8 5 -8 5" else "m8 -5 l-8 5 8 5"
        pure (s!"M{side} {a.y} Q{rail} {a.y} {rail} {a.y+44} V{b.y-44} Q{rail} {b.y} {side} {b.y} {tip}",
          rail, (a.y+b.y)/2)
    let width := name.length*9 + 12
    drawing := drawing ++ s!"<g data-link=\"{i}\"><path d=\"{path}\"/>" ++
      s!"<rect x=\"{cx-width/2}\" y=\"{cy-12}\" width=\"{width}\" height=\"24\" rx=\"4\" stroke=\"none\" fill=\"#ffffff\"/>" ++
      text cx (cy+5) name "verb" 15 ++ "</g>"
  for n in nodes do
    let title := label ids n.id
    guard (title.length ≤ 28)
    drawing := drawing ++ s!"<g data-concept=\"{ids.idxOf n.id}\">" ++
      box (n.x-n.halfWidth) (n.y-22) (2*n.halfWidth) 44 "concept" "#ffffff" ++
      text n.x (n.y+6) title "identity" (if title.length > 22 then 16 else 18) ++ "</g>"
  return canvas 640 (nodes.foldl (fun h n => max h (n.y+72)) 0) drawing

def overview (catalog : Array Json) : Json := Id.run do
  let entities := catalog.toList.filter (·.getObjValD "kind" == .str "entity")
  let links := catalog.toList.filterMap fun item => do
    guard (item.getObjValD "kind" == .str "relationship")
    return Link.mk (← (item.getObjValAs? String "source").toOption)
      (← (item.getObjValAs? String "id").toOption) (← (item.getObjValAs? String "target").toOption)
  if links.isEmpty then return .null
  let links := links.mergeSort (·.relationship ≤ ·.relationship)
  let ids := (links.flatMap (fun l => [l.source,l.target])).eraseDups.mergeSort
  let relationships := links.map (·.relationship)
  let names := relationships.map (uniqueCaption relationships)
  let descriptions := links.zipWith (fun l name =>
    s!"{label ids l.source} → {name} → {label ids l.target}") names
  return Json.mkObj [("entities", toJson ids), ("links", toJson links), ("description", String.intercalate "\n" descriptions),
    ("svg", toJson (draw ids links names entities))]

end Reglur.Diagram.Concepts
