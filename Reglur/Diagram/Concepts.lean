import Reglur.Diagram.Canvas
import Reglur.Reading.Model

/-!
Arrange the domain once for both levels of detail. The compact drawing
uses fixed dimensions. The full view lets the fields and notes size each row.
-/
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

private def layers (ids : List String) (links : List Link) : List (List String) := Id.run do
  let mut remaining := ids
  let mut rows := []
  while let first :: tail := remaining do
    let (sources, rest) :=
      remaining.partition fun id =>
        ! links.any (fun l => l.target == id && remaining.contains l.source)
    -- Break a cycle at its first qualified name. Keep the returning arrow.
    let row := if sources.isEmpty then [first] else sources
    let parent := fun id =>
      rows.reverse.findSome? fun previous =>
        previous.findIdx? fun source => links.any (fun l => l.source == source && l.target == id)
    rows := rows ++ [row.mergeSort (fun a b => (parent a).getD 0 ≤ (parent b).getD 0)]
    remaining := if sources.isEmpty then tail else rest
  return rows

-- Larger graphs and cycles use flexible rows in both views.
private def bands (rows : List (List String)) (links : List Link) : List (List String) := Id.run do
  let mut result := []
  for (row, i) in rows.zipIdx do
    result := result ++ [row]
    let next := rows[i + 1]?.getD []
    let outgoing := row.flatMap fun id => links.filter (·.source == id)
    let (direct, other) := outgoing.partition fun l => next.contains l.target
    let ordered := direct.mergeSort (fun a b => next.idxOf a.target ≤ next.idxOf b.target)
    let edges := other.take 1 ++ ordered ++ other.drop 1
    if !edges.isEmpty then result := result ++ [edges.map (·.relationship)]
  return result

private def layout (rows : List (List String)) (links : List Link) : Option (List Node) := do
  guard (rows.length ≤ 6 && rows.all (·.length ≤ 2))
  let ids := rows.flatten
  let single := rows.all (·.length == 1)
  let mut nodes : List Node := []
  for (row, i) in rows.zipIdx do
    let parentX := fun id =>
      let parent :=
        nodes.reverse.find? fun n => links.any (fun l => l.source == n.id && l.target == id)
      (parent.map (·.x)).getD 320
    for (id, j) in row.zipIdx do
      let x :=
        if single then
          320
        else if row.length == 1 then
          parentX id
        else
          160 + j * 320
      nodes := nodes ++ [{ id, x, y := 60 + 134 * i }]
  -- Fold a short final pair into the spare column.
  if let last :: previous :: rest := nodes.reverse then
    let tailLinks := links.filter (·.target == last.id)
    if let [edge] := tailLinks then
      if !single && previous.x == 160 && last.x == 160 && edge.source == previous.id
          && rest.all (·.y < previous.y) && (caption edge.relationship).length ≤ 12
          && [previous, last].all (fun n => (label ids n.id).length ≤ 18) then
        return rest.reverse ++ [
          { previous with halfWidth := 102 },
          { last with x := 480, y := previous.y, halfWidth := 102 }
        ]
  return nodes

private structure Group where
  title : String
  members : List String
  above : Bool
deriving ToJson

private def snapshots (ids : List String) (entities : List Json) : Json × List Group :=
  let declared :=
    entities.map fun e => (
      (e.getObjValAs? String "id").toOption.getD "",
      (e.getObjValAs? (List String) "snapshots").toOption.getD []
    )
  let names := (declared.flatMap Prod.snd).eraseDups.mergeSort
  let groups :=
    names.filterMap fun name => do
      let members := ids.filter fun id => ((declared.lookup id).getD []).contains name
      let title := label names name
      guard (members.length ≥ 2 && title.length ≤ 26)
      return Group.mk title members true
  let titles := Json.mkObj (names.map fun name => (name, .str (label names name)))
  (titles, groups.mergeSort (·.members.length ≥ ·.members.length))

-- A boundary encloses exactly the collections of one declared snapshot.
-- Prefer the larger snapshot if two share a collection.
private def boundaries (nodes : List Node) (candidates : List Group)
    : String × Array Group := Id.run do
  let mut groups : Array Group := #[]
  let mut result := ""
  for snapshot in candidates do
    let group := nodes.filter fun n => snapshot.members.contains n.id
    if group.any (fun n => groups.any (·.members.contains n.id)) then continue
    let left := group.foldl (fun x n => min x n.x) 640
    let right := group.foldl (fun x n => max x n.x) 0
    let top := group.foldl (fun y n => min y n.y) 1000
    let bottom := group.foldl (fun y n => max y n.y) 0
    if nodes.any (fun n =>
        left ≤ n.x && n.x ≤ right && top ≤ n.y && n.y ≤ bottom && !(group.any (·.id == n.id))) then
      continue
    let title := snapshot.title
    let above := top == 60
    groups := groups.push ⟨title, group.map (·.id), above⟩
    result :=
      result
        ++ box (left - 152) (top - if above then 58 else 38) (right - left + 304)
          (bottom - top + 96) "snapshot" "#f5f2fb" "#c8bde3"
        ++ text ((left + right) / 2) (if above then top - 34 else bottom + 46) title
          "snapshot-title" 16
  return (result, groups)

-- The HTML cards use the same positions as the drawing, with room for
-- fields and notes. Parallel arrows share the column of their target.
private structure Placement where
  id : String
  x : Nat
  row : Nat
  column : String
  parallel : String

private def Node.column (n : Node) : String :=
  if n.x < 320 then
    "left"
  else if n.x > 320 then
    "right"
  else
    "center"

private structure Drawing where
  svg : String
  places : List Placement
  groups : Array Group

private def draw
    (rows : List (List String)) (ids : List String) (links : List Link) (names : List String)
    (candidates : List Group)
    : Option Drawing := do
  let nodes ← layout rows links
  let mut places := nodes.map fun n => Placement.mk n.id n.x n.y n.column ""
  let (frames, groups) := boundaries nodes candidates
  let mut drawing := frames
  let mut lanes := []
  let mut bypasses := 0
  let mut branches := []
  for ((link, name), i) in (links.zip names).zipIdx do
    let some a := nodes.find? (·.id == link.source)
      | none
    let some b := nodes.find? (·.id == link.target)
      | none
    guard (a.y < b.y || (a.y == b.y && a.x < b.x && a.halfWidth == 102))
    let parallel := links.filter (fun l => l.source == a.id && l.target == b.id)
    guard (parallel.length ≤ 2 && name.length ≤ (if parallel.length == 2 then 14 else 26))
    let first := parallel.head?.any (·.relationship == link.relationship)
    let offset :=
      if parallel.length == 1 then
        72
      else if first then
        0
      else
        144
    let x := b.x + offset - 72
    let y := b.y - 53
    let (path, cx, cy) ←
      if b.y == a.y then do
        places := ⟨link.relationship, (a.x + b.x) / 2, a.y, "across", ""⟩ :: places
        pure (
          s!"M{a.x + a.halfWidth} {a.y} H{b.x - b.halfWidth} m-8 -5 l8 5 -8 5",
          (a.x + b.x) / 2,
          a.y - 17
        )
      else if b.y == a.y + 134 then do
        guard (! lanes.contains (x, y))
        lanes := (x, y) :: lanes
        let pair :=
          if parallel.length == 1 then
            ""
          else if first then
            "first"
          else
            "second"
        let branch := a.x == 160 && b.x == 480 || a.x == 480 && b.x == 160
        places :=
          ⟨
            link.relationship,
            if branch then 320 else x,
            y,
            if branch then "branch" else b.column,
            pair
          ⟩ :: places
        if a.x != b.x then
          guard (parallel.length == 1 && ! branches.contains a.y)
          branches := a.y :: branches
        let start :=
          if a.x == b.x then
            x
          else if a.x < b.x then
            a.x + 88
          else
            a.x - 88
        let bend := a.y + 48
        pure (
          s!"M{start} {a.y + 22} C{start} {bend} {x} {bend} {x} {y - 12} m0 24 V{b.y - 22} m-5 -8 \
            l5 8 5 -8",
          x,
          y
        )
      else do
        -- Skip an intermediate rank only when both outside lanes are clear.
        guard (nodes.all (·.x == 320) && bypasses < 2 && name.length ≤ 16)
        let left := bypasses == 0
        bypasses := bypasses + 1
        let side := if left then a.x - a.halfWidth else a.x + a.halfWidth
        let rail := if left then 92 else 548
        let mid := (a.y + b.y) / 2
        places :=
          ⟨link.relationship, rail, mid, if left then "outer-left" else "outer-right", ""⟩ :: places
        let tip := if left then "m-8 -5 l8 5 -8 5" else "m8 -5 l-8 5 8 5"
        pure (
          s!"M{side} {a.y} Q{rail} {a.y} {rail} {a.y + 44} V{mid - 12} m0 24 V{b.y - 44} Q{rail} \
            {b.y} {side} {b.y} {tip}",
          rail,
          mid
        )
    let width := name.length * 9 + 12
    drawing :=
      drawing ++ s!"<g data-link=\"{i}\"><path d=\"{path}\"/>"
        ++ box (cx - width / 2) (cy - 12) width 24 "link-target" "transparent" "none"
        ++ lineLabel cx (cy + 5) name ++ "</g>"
  for n in nodes do
    let title := label ids n.id
    guard (title.length ≤ 28)
    drawing :=
      drawing ++ s!"<g data-concept=\"{ids.idxOf n.id}\">"
        ++ heading (n.x - n.halfWidth) (n.y - 22) (2 * n.halfWidth) 44 title
          (if title.length > 22 then 16 else 18)
        ++ "</g>"
  return ⟨canvas 640 (nodes.foldl (fun h n => max h (n.y + 72)) 0) drawing, places, groups⟩

/-
A returning arrow or a large fan-out can run through another card.
In that case, keep one row per source and label the far end of each
arrow with a reference to its target. A sheet fits on a printed page.
-/
private structure Sheet where
  rows : List (List String)
  svg : String
  description : String
deriving ToJson

private def sheets
    (ids : List String) (links : List Link) (names : List String) (candidates : List Group)
    : Option (List Sheet × Array Group) := do
  guard (ids.all (fun id => (label ids id).length ≤ 24) && names.all (·.length ≤ 22))
  let arrows := (links.zip names).zipIdx
  let outgoing := fun id => arrows.filter (·.1.1.source == id)
  let height := fun id => max 66 ((outgoing id).length * 46 + 18)
  let mut remaining := ids
  let mut groups := #[]
  let mut blocks := []
  for group in candidates do
    unless group.members.all remaining.contains do
      continue
    let size := (group.members.map height).sum + 44
    if size > 900 then continue
    groups := groups.push group
    remaining := remaining.removeAll group.members
    blocks := blocks ++ [(some group.title, group.members, size)]
  let mut pages := []
  let mut rows := []
  let mut body := ""
  let mut descriptions := []
  let mut top := 0
  for (title, members, size) in blocks ++ remaining.map (fun id => (none, [id], height id)) do
    if top > 0 && top + size > 640 then
      pages := pages ++ [Sheet.mk rows (canvas 720 top body) (String.intercalate "\n" descriptions)]
      rows := []
      body := ""
      descriptions := []
      top := 0
    if let some name := title then
      body :=
        body ++ box 2 (top + 2) 716 (size - 4) "snapshot" "#f5f2fb" "#c8bde3"
          ++ text 360 (top + 26) name "snapshot-title" 17
      top := top + 34
    for id in members do
      let edges := outgoing id
      let source := label ids id
      let mid := top + height id / 2
      rows := rows ++ [id :: edges.map (·.1.1.relationship)]
      body :=
        body ++ s!"<g data-concept=\"{ids.idxOf id}\">" ++ heading 16 (mid - 22) 224 44 source
          ++ "</g>"
      if edges.isEmpty then descriptions := descriptions ++ [source]
      for (((link, name), index), i) in edges.zipIdx do
        let target := label ids link.target
        let y := if edges.length == 1 then mid else top + 32 + i * 46
        let path := s!"M240 {mid} C280 {mid} 254 {y} 298 {y} H480 m-7 -5 l7 5 -7 5"
        body :=
          body ++ s!"<g data-link=\"{index}\"><path d=\"{path}\"/>"
            ++ box 282 (y - 16) 190 32 "link-target" "transparent" "none"
            ++ lineLabel 378 (y + 5) name ++ "</g>"
            ++ s!"<g data-target=\"{ids.idxOf link.target}\">"
            ++ text 594 (y + 5) target "target-name" 17 ++ "</g>"
        descriptions := descriptions ++ [s!"{source} → {name} → {target}"]
      top := top + height id
    if title.isSome then top := top + 10
  return (pages ++ [⟨rows, canvas 720 top body, String.intercalate "\n" descriptions⟩], groups)

def overview (catalog : Array Json) : Json := Id.run do
  let entities := catalog.toList.filter (·.getObjValD "kind" == .str "entity")
  let links :=
    catalog.toList.filterMap fun item => do
      guard (item.getObjValD "kind" == .str "relationship")
      return Link.mk (← (item.getObjValAs? String "source").toOption)
        (← (item.getObjValAs? String "id").toOption)
        (← (item.getObjValAs? String "target").toOption)
  let links := links.mergeSort (·.relationship ≤ ·.relationship)
  let declared := entities.filterMap fun e => (e.getObjValAs? String "id").toOption
  let endpoints := links.flatMap (fun l => [l.source, l.target])
  let ids := (declared ++ endpoints).eraseDups.mergeSort
  if ids.isEmpty then return .null
  let rows := layers ids links
  let relationships := links.map (·.relationship)
  let names := relationships.map (uniqueCaption relationships)
  let isolated := ids.filter fun id => ! endpoints.contains id
  let descriptions :=
    isolated.map (label ids) ++ links.zipWith
      (fun l name => s!"{label ids l.source} → {name} → {label ids l.target}")
      names
  let (titles, candidates) := snapshots ids entities
  let drawing := draw rows ids links names candidates
  let places := (drawing.map (·.places)).getD []
  let (pages, groups) :=
    match drawing with
    | some picture => ([], picture.groups)
    | none => (sheets ids links names candidates).getD ([], #[])
  let rows :=
    if !pages.isEmpty then
      pages.flatMap (·.rows)
    else if places.isEmpty then
      bands rows links
    else
      (places.map (·.row)).eraseDups.mergeSort.map fun y =>
        ((places.filter (·.row == y)).mergeSort (·.x ≤ ·.x)).map (·.id)
  let positions :=
    Json.mkObj (places.map fun p =>
      (p.id, Json.mkObj [("column", p.column), ("parallel", p.parallel)]))
  return Json.mkObj [
    ("entities", toJson ids), ("links", toJson links),
    ("description", String.intercalate "\n" descriptions),
    ("bands", toJson rows), ("positions", positions),
    ("snapshots", titles), ("groups", toJson groups), ("sheets", toJson pages),
    ("svg", toJson (drawing.map (·.svg)))
  ]

end Reglur.Diagram.Concepts
