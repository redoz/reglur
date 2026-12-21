import Reglur.Lifecycle

/-! A small layered layout for lifecycle graphs. Rank by breadth-first
    distance, keep siblings together, then route each edge in its original
    direction. Unsupported graphs use the publication's transition table. -/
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
private def rowHeight := 138
private def sideMargin := 60

private def layers (life : Lifecycle Name) : Option (List (List Name)) := do
  let mut ranks := [[life.initial]]
  let mut seen := [life.initial]
  -- The reading column fits at most three ranks.
  for _ in [:2] do
    let next := (ranks.getLast!.flatMap fun parent =>
      life.transitions.filterMap fun (a,b) =>
        if a == parent && !seen.contains b then some b else none).eraseDups
    if next.isEmpty then break
    guard (next.length ≤ 4)
    ranks := ranks ++ [next]
    seen := seen ++ next
  guard (life.transitions.all fun (a,b) => seen.contains a && seen.contains b)
  guard (life.terminal.all fun s => ranks.getLast!.contains s)
  return ranks

private def positions (ranks : List (List Name)) (pitch height : Nat) : List (Name × Point) :=
  ranks.zipIdx.flatMap fun (level, col) =>
    let x := sideMargin + stateWidth/2 + col*pitch
    level.zipIdx.map fun (name, row) =>
      (name, ⟨x, (2*row+1)*height/(2*level.length)⟩)

-- Each destination has a horizontal stretch for its label. Opposing
-- directions use distinct ports on both states and separate label lanes.
private def route (left right : Point) (forward paired : Bool) : Route :=
  let port := if left.y == right.y then left.y else if left.y < right.y then left.y+10 else left.y-10
  let y := if !paired then port else if forward then port-8 else port+8
  let rail := if !paired then right.y else if forward then right.y-16 else right.y+16
  let gap := stateWidth/2 + 1
  { left := ⟨left.x+gap, y⟩, right := ⟨right.x-gap, rail⟩
    bend := if y == rail then 0 else 88
    forward, labelAbove := !paired || forward }

private def routes (states : List (Name × Point)) (edges : List (Name × Name))
    (pitch : Nat) : Option (List Route) := do
  let mut parents : NameMap Name := {}
  let mut result := []
  for (a,b) in edges do
    let p ← states.lookup a
    let q ← states.lookup b
    let forward := p.x < q.x
    let (parent, child, left, right) := if forward then (a,b,p,q) else (b,a,q,p)
    -- A long edge would cross a rank. Multiple parents would share a label lane.
    guard (right.x - left.x == pitch)
    guard ((parents.find? child).getD parent == parent)
    parents := parents.insert child parent
    result := route left right forward (edges.contains (b,a)) :: result
  return result.reverse

def layered (life : Lifecycle Name) : Option Layout := do
  let edges := life.transitions
  guard (!edges.isEmpty && edges.eraseDups.length == edges.length)
  let ranks ← layers life
  let pitch := if ranks.length == 2 then 438 else 274
  let height := (ranks.map List.length).max?.getD 1 * rowHeight
  let width := sideMargin*2 + stateWidth + pitch*(ranks.length-1)
  let states := positions ranks pitch height
  let terminals ← life.terminal.mapM fun name => states.lookup name
  return { width, height, states, terminals, routes := ← routes states edges pitch }

end Reglur.Diagram
