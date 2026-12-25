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
deriving Inhabited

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
  titleX? : Option Nat := none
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
      return { title, members, above := true : Group }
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
    groups := groups.push { snapshot with members := group.map (·.id), above }
    result :=
      result
        ++ box (left - 152) (top - if above then 58 else 38) (right - left + 304)
          (bottom - top + 96) "snapshot" "#f5f2fb" "#c8bde3"
        ++ text ((left + right) / 2) (if above then top - 34 else bottom + 46) title
          "snapshot-title" 16
  return (result, groups)

-- The HTML cards use the same positions as the drawing, with room for
-- fields and notes. Parallel arrows share the column of their target.
private structure Route where
  sourceX : Nat
  bendX : Nat
  bendY : Nat
  targetX : Nat
deriving ToJson

private structure Placement where
  id : String
  x : Nat
  row : Nat
  column : String := ""
  parallel : String := ""
  route : Option Route := none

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
  width : Nat := 0

private def arrow (ids : List String) (link : Link) (i : Nat) (path name : String) (x y : Nat) :=
  let width := name.length * 9 + 12
  s!"<g data-link=\"{i}\" data-from=\"{ids.idxOf link.source}\" \
      data-to=\"{ids.idxOf link.target}\"><path d=\"{path}\"/>"
    ++ box (x - width / 2) (y - 12) width 24 "link-target" "transparent" "none"
    ++ lineLabel x (y + 5) name ++ "</g>"

private def draw
    (rows : List (List String)) (ids : List String) (links : List Link) (names : List String)
    (candidates : List Group)
    : Option Drawing := do
  let nodes ← layout rows links
  let mut places := nodes.map fun n => Placement.mk n.id n.x n.y n.column "" none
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
        places := ⟨link.relationship, (a.x + b.x) / 2, a.y, "across", "", none⟩ :: places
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
            pair,
            none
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
          ⟨link.relationship, rail, mid, if left then "outer-left" else "outer-right", "", none⟩
            :: places
        let tip := if left then "m-8 -5 l8 5 -8 5" else "m8 -5 l-8 5 8 5"
        pure (
          s!"M{side} {a.y} Q{rail} {a.y} {rail} {a.y + 44} V{mid - 12} m0 24 V{b.y - 44} Q{rail} \
            {b.y} {side} {b.y} {tip}",
          rail,
          mid
        )
    drawing := drawing ++ arrow ids link i path name cx cy
  for n in nodes do
    let title := label ids n.id
    guard (title.length ≤ 28)
    drawing :=
      drawing ++ s!"<g data-concept=\"{ids.idxOf n.id}\">"
        ++ heading (n.x - n.halfWidth) (n.y - 22) (2 * n.halfWidth) 44 title
          (if title.length > 22 then 16 else 18)
        ++ "</g>"
  return ⟨canvas 640 (nodes.foldl (fun h n => max h (n.y + 72)) 0) drawing, places, groups, 0⟩

private def distance (a b : Nat) := a - b + (b - a)

-- Keep snapshots intact. Place ungrouped cards alongside the snapshots
-- they connect, and keep disconnected parts of the graph together.
private def blocks (ids : List String) (links : List Link) (groups : Array Group)
    : List (List String) := Id.run do
  let members := groups.toList.map (·.members)
  let mut parts := members ++ (ids.removeAll members.flatten).map (fun id => [id])
  for l in links do
    let (joined, rest) := parts.partition fun p => p.contains l.source || p.contains l.target
    if joined.length > 1 then parts := joined.flatten :: rest
  let (isolated, connected) := parts.partition (·.length == 1)
  let mut result := []
  for part in connected.mergeSort (·.length ≥ ·.length) do
    let loose := part.removeAll members.flatten
    let mut pending := members.filter fun g => g.any part.contains
    if !loose.isEmpty then pending := pending ++ [loose]
    let weight := fun a b =>
      (links.filter fun l =>
        (List.contains a l.source && List.contains b l.target)
          || (List.contains a l.target && List.contains b l.source)).length
    let mut chain := pending.take 1
    pending := pending.drop 1
    while !pending.isEmpty do
      let options :=
        pending.flatMap fun p =>
          [(weight p (chain.headD []), p, true), (weight p (chain.getLast?.getD []), p, false)]
      let some (_, p, left) := (options.mergeSort (·.1 ≥ ·.1)).head?
        | break
      chain := if left then p :: chain else chain ++ [p]
      pending := pending.erase p
    result := result ++ chain
  return if isolated.isEmpty then result else result ++ [isolated.flatten]

-- Exchange cards within each block to shorten links. Skipping an entire
-- row costs more than a horizontal move because it needs an outside lane.
private def arrange (parts : List (List String)) (links : List Link) : List Node := Id.run do
  let mut nodes : Array Node := #[]
  let mut row := 0
  for part in parts do
    let count := (part.length + 4) / 5
    let columns := (part.length + count - 1) / count
    for (id, i) in part.zipIdx do
      let size := min columns (part.length - i / columns * columns)
      nodes := nodes.push (Node.mk id (5 - size + 2 * (i % columns)) (row + i / columns) 0)
    row := row + count
  let indices := fun id => nodes.findIdx (·.id == id)
  let pairs := links.map fun l => (indices l.source, indices l.target)
  let cost := fun (order : Array Node) =>
    pairs.foldl
      (fun (total : Nat) (i, j) =>
        let a := order[i]!
        let b := order[j]!
        let dy := distance a.y b.y
        let dx := distance a.x b.x
        total + dx * dx + dy + 100 * (dy - 1))
      0
  let mut best := cost nodes
  for _ in [:4] do
    let before := best
    for part in parts do
      let slots := (part.map indices).toArray
      for (i, k) in slots.zipIdx do
        for j in slots.extract (k + 1) (k + 25) do
          let a := nodes[i]!
          let b := nodes[j]!
          let trial := (nodes.set! i { b with id := a.id }).set! j { a with id := b.id }
          let score := cost trial
          if score < best then
            nodes := trial
            best := score
    if best == before then break
  return nodes.toList

private structure Span where
  edge : Nat
  gap : Nat
  start : Nat
  stop : Nat
  label : Bool
  y : Nat := 0
deriving Inhabited

private structure Port where
  edge : Nat
  source : Bool
  card : Node
  gap : Nat
  toward : Nat
  x : Nat := 0
deriving Inhabited

private def ports (links : List Link) (node : String → Node) (center : Node → Nat) (width : Nat)
    : List Port := Id.run do
  let mut ends := []
  for (link, i) in links.zipIdx do
    let a := node link.source
    let b := node link.target
    let endpoint := fun (n other : Node) source =>
      let gap := n.y + if n.y < other.y then 1 else 0
      let toward :=
        if distance n.y other.y ≤ 1 then
          center other
        else if center n + center other ≤ width then
          0
        else
          width
      Port.mk i source n gap toward 0
    ends := endpoint a b true :: endpoint b a false :: ends
  let mut placed := []
  for p in ends do
    let here := ends.filter fun q => p.card.id == q.card.id && p.gap == q.gap
    let order : Port → Port → Bool := fun a b =>
      if a.toward == b.toward && a.toward < center p.card then
        a.edge ≤ b.edge
      else
        a.toward ≤ b.toward
    let index := (here.mergeSort order).findIdx fun q => p.edge == q.edge && p.source == q.source
    let x := center p.card + (2 * index + 1) * 144 / (2 * here.length) - 72
    let occupied :=
      placed.any fun (q : Port) => q.edge != p.edge && q.gap == p.gap && distance q.x x < 10
    placed := { p with x := if occupied then x + 16 else x } :: placed
  return placed

-- A gap has as many horizontal tracks as necessary. Disjoint arrows
-- share a track. A returning arrow gets a separate port at each end.
private def tracks (spans : List Span) (ends : List Port) (rows : Nat)
    : Array Nat × List Span := Id.run do
  let mut levels := #[]
  let mut placed := []
  let mut y := 10
  for gap in [:rows + 1] do
    let mut lanes : Array (List Span) := #[]
    let left := fun (s : Span) => min (min s.start s.stop) ((s.start + s.stop) / 2 - 84)
    let right := fun (s : Span) => max (max s.start s.stop) ((s.start + s.stop) / 2 + 84)
    let here := spans.filter (·.gap == gap)
    let width := here.foldl (fun w s => max w (right s)) 0
    -- Nest the shortest loops closest to the card.
    let order := fun (s : Span) =>
      let higher := ends.any fun p => p.edge == s.edge && p.card.y < gap
      let length := distance s.start s.stop
      if higher then width - length else 2 * width - length
    for (s, _) in (here.map fun s => (s, order s)).mergeSort (·.2 ≤ ·.2) do
      let i :=
        lanes.findIdx fun lane =>
          lane.all fun other => right other + 12 < left s || right s + 12 < left other
      lanes := if i == lanes.size then lanes.push [s] else lanes.modify i (s :: ·)
      placed := { s with y := y + 16 + 34 * i } :: placed
    y := y + 34 * lanes.size + 56
    levels := levels.push y
    y := y + 42
  return (levels, placed)

private def network
    (ids : List String) (links : List Link) (names : List String) (candidates : List Group)
    : Drawing := Id.run do
  let mut groups : Array Group := #[]
  for g in candidates do
    unless groups.any (fun other => g.members.any other.members.contains) do
      groups := groups.push g
  let grid := arrange (blocks ids links groups) links
  let node := fun id => (grid.find? (·.id == id)).getD default
  let skips := links.filter fun l => distance (node l.source).y (node l.target).y > 1
  let pitch := max 202 (ids.foldl (fun w id => max w ((label ids id).length * 8 + 36)) 0)
  let margin := 8 + skips.length * 14
  let columns := 5 - grid.foldl (fun m n => min n.x m) 5
  let width := 2 * margin + columns * pitch
  let center := fun (n : Node) => margin + (n.x + columns - 4) * pitch / 2
  let ends := ports links node center width
  let mut spans := []
  let mut bypass := 0
  for i in [:links.length] do
    let a := (ends.find? fun p => p.edge == i && p.source).getD default
    let b := (ends.find? fun p => p.edge == i && !p.source).getD default
    if a.gap == b.gap then
      spans := Span.mk i a.gap a.x b.x true 0 :: spans
    else
      bypass := bypass + 14
      let rail := if a.toward == 0 then margin - bypass else width - margin + bypass
      spans := Span.mk i a.gap a.x rail true 0 :: Span.mk i b.gap rail b.x false 0 :: spans
  let (levels, routed) := tracks spans ends (1 + grid.foldl (fun m n => max n.y m) 0)
  let mut drawing := ""
  let mut places := []
  for (group, i) in groups.zipIdx do
    let cards := group.members.map node
    let left := cards.foldl (fun x n => min x (center n)) width - pitch / 2
    let right := cards.foldl (fun x n => max x (center n)) 0 + pitch / 2
    let row := cards.foldl (fun y n => min y n.y) levels.size
    let top := levels[row]! - 52
    let bottom := cards.foldl (fun y n => max y levels[n.y]!) 0 + 34
    let cuts := ends.filter (fun p => p.gap == row && p.card.y == row)
    let gaps := (left :: (cuts.map (·.x)).mergeSort ++ [right])
    let (a, b) :=
      (gaps.zip (gaps.drop 1)).foldl
        (fun (l, r) (x, y) => if y - x > r - l then (x, y) else (l, r))
        (left, left)
    let titleX := (a + b) / 2
    groups := groups.set! i { group with titleX? := some titleX }
    drawing :=
      drawing ++ box left top (right - left) (bottom - top) "snapshot" "#f5f2fb" "#c8bde3"
        ++ text titleX (top + 21) group.title "snapshot-title" 16
  for ((l, name), i) in (links.zip names).zipIdx do
    let a := node l.source
    let b := node l.target
    let first := (routed.find? (fun s => s.edge == i && s.label)).getD default
    let last := (routed.find? (fun s => s.edge == i && !s.label)).getD first
    let start := if first.gap == a.y then levels[a.y]! - 20 else levels[a.y]! + 20
    let stop := if last.gap == b.y then levels[b.y]! - 20 else levels[b.y]! + 20
    let tip := if last.gap == b.y then "m-5 -8 l5 8 5 -8" else "m-5 8 l5 -8 5 8"
    let path :=
      s!"M{first.start} {start} V{first.y} H{first.stop} V{last.y} H{last.stop} V{stop} {tip}"
    let x := (first.start + first.stop) / 2
    let column := if a.y == b.y then "above" else ""
    let route : Route := ⟨first.start, first.stop, last.y, last.stop⟩
    places :=
      { id := l.relationship, x, row := first.y, column, route := some route : Placement } :: places
    drawing := drawing ++ arrow ids l i path name x first.y
  for n in grid do
    let x := center n
    let y := levels[n.y]!
    places := { id := n.id, x, row := y : Placement } :: places
    let title := label ids n.id
    drawing :=
      drawing ++ s!"<g data-concept=\"{ids.idxOf n.id}\">"
        ++ heading (x - pitch / 2 + 14) (y - 20) (pitch - 28) 40 title
          (if title.length > 20 then 15 else 17)
        ++ "</g>"
  return ⟨canvas width (levels.back! - 36) drawing, places, groups, width⟩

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
  let drawing :=
    match draw rows ids links names candidates with
    | some picture => picture
    | none => network ids links names candidates
  let places := drawing.places
  let rows :=
    (places.map (·.row)).eraseDups.mergeSort.map fun y =>
      ((places.filter (·.row == y)).mergeSort (·.x ≤ ·.x)).map (·.id)
  let positions :=
    Json.mkObj (places.map fun p => (
      p.id,
      Json.mkObj [
        ("column", p.column), ("parallel", p.parallel),
        ("x", p.x), ("y", p.row), ("route", toJson p.route)
      ]
    ))
  return Json.mkObj [
    ("entities", toJson ids), ("links", toJson links),
    ("description", String.intercalate "\n" descriptions),
    ("bands", toJson rows), ("positions", positions),
    ("snapshots", titles), ("groups", toJson drawing.groups), ("width", drawing.width),
    ("svg", drawing.svg)
  ]

end Reglur.Diagram.Concepts
