import Reglur.Lifecycle

/-!
A small layered layout for lifecycle graphs. Rank by breadth-first
distance, keep siblings together, then route each edge in its original
direction. Unsupported graphs use the publication's transition table.
-/
namespace Reglur.Diagram

open Lean

structure Point where
  x : Nat
  y : Nat
deriving Inhabited

structure Route where
  left : Point
  right : Point
  bend : Nat
  forward : Bool
  labelAbove : Bool

structure Layout where
  width : Nat
  height : Nat
  states : List (Name × Point)
  routes : List Route
  terminals : List Point

def stateWidth := 120
def stateHeight := 52
private def sideMargin := 60

private def layers (life : Lifecycle Name) : Option (List (List Name)) := do
  let mut ranks := [[life.initial]]
  let mut seen := [life.initial]
  -- The reading column fits at most three ranks.
  for _ in [:2] do
    let next :=
      (ranks.getLast!.flatMap fun parent =>
        life.transitions.filterMap fun (a, b) =>
          if a == parent && ! seen.contains b then some b else none).eraseDups
    if next.isEmpty then break
    guard (next.length ≤ 4)
    ranks := ranks ++ [next]
    seen := seen ++ next
  guard (life.transitions.all fun (a, b) => seen.contains a && seen.contains b)
  return ranks

/--
Give each first branch a band of its own. A branch that ends early
occupies one row; a continuing branch sits midway between its children.
-/
private def positions (life : Lifecycle Name) (ranks : List (List Name)) (pitch rowHeight : Nat)
    : List (Name × Point) × Nat := Id.run do
  let start := sideMargin + stateWidth / 2
  let mut states := []
  let mut top := 0
  let last := ranks[2]?.getD []
  for parent in ranks[1]?.getD [] do
    let children := last.filter fun child => life.transitions.contains (parent, child)
    let height := max 1 children.length * rowHeight
    states := (parent, ⟨start + pitch, top + height / 2⟩) :: states
    for (child, row) in children.zipIdx do
      states := (child, ⟨start + 2 * pitch, top + row * rowHeight + rowHeight / 2⟩) :: states
    top := top + height
  return ((life.initial, ⟨start, top / 2⟩) :: states.reverse, top)

-- Each destination has a horizontal stretch for its label. Opposing
-- directions use distinct ports on both states and separate label lanes.
private def route (left right : Point) (forward paired : Bool) : Route :=
  let port :=
    if left.y == right.y then
      left.y
    else if left.y < right.y then
      left.y + 10
    else
      left.y - 10
  let y :=
    if !paired then
      port
    else if forward then
      port - 8
    else
      port + 8
  let rail :=
    if !paired then
      right.y
    else if forward then
      right.y - 16
    else
      right.y + 16
  let gap := stateWidth / 2
  {
    left := ⟨left.x + gap, y⟩
    right := ⟨right.x - gap, rail⟩
    bend := if y == rail then 0 else 88
    forward
    labelAbove := !paired || forward
  }

private def routes (states : List (Name × Point)) (edges : List (Name × Name)) (pitch : Nat)
    : Option (List Route) := do
  let mut parents : NameMap Name := {}
  let mut result := []
  for (a, b) in edges do
    let p ← states.lookup a
    let q ← states.lookup b
    let forward := p.x < q.x
    let (parent, child, left, right) := if forward then (a, b, p, q) else (b, a, q, p)
    -- A long edge would cross a rank. Multiple parents would share a label lane.
    guard (right.x - left.x == pitch)
    guard ((parents.find? child).getD parent == parent)
    parents := parents.insert child parent
    result := route left right forward (edges.contains (b, a)) :: result
  return result.reverse

def layered (life : Lifecycle Name) (compact := false) : Option Layout := do
  let edges := life.transitions
  guard (!edges.isEmpty && edges.eraseDups.length == edges.length)
  let ranks ← layers life
  guard (ranks.length ≥ 2)
  let pitch :=
    if compact then
      224
    else if ranks.length == 2 then
      438
    else
      354
  let (states, height) := positions life ranks pitch (if compact then 88 else 138)
  let width := sideMargin * 2 + stateWidth + pitch * (ranks.length - 1)
  let terminals ← life.terminal.mapM fun name => states.lookup name
  return { width, height, states, terminals, routes := ← routes states edges pitch }

end Reglur.Diagram
