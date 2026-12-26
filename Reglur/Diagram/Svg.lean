import Reglur.Diagram.Canvas
import Reglur.Diagram.Layered
import Reglur.Reading.Transitions

/-!
Standalone lifecycle illustrations. The SVG carries its print styling;
HTML adds theme colours and interaction by declared edge index.
-/
namespace Reglur.Diagram

open Lean

private def stateNode (name : Name) (p : Point) : Option String := do
  let label := (Reading.words name).capitalize
  guard (label.length ≤ 12)
  let x := p.x - stateWidth / 2
  let y := p.y - stateHeight / 2
  return s!"<g class=\"state\" transform-origin=\"{p.x}px {p.y}px\">"
    ++ heading x y stateWidth stateHeight label (if label.length > 10 then 15 else 18) ++ "</g>"

private def arrow (i : Nat) (r : Route) (label : Reading.TransitionLabel) : String :=
  let ⟨x, y⟩ := r.left
  let ⟨endX, rail⟩ := r.right
  let control := x + r.bend / 2
  let line := s!"M{x} {y} C{control} {y} {control} {rail} {x + r.bend} {rail} H{endX}"
  let tip :=
    if r.forward then s!"M{endX - 8} {rail - 5}l8 5 -8 5" else s!"M{x + 8} {y - 5}l-8 5 8 5"
  let space := endX - x - r.bend
  let mid := endX - space / 2
  let baseline := if r.labelAbove then rail - 13 else rail + 26
  let caption :=
    if label.caption.isEmpty || label.caption.length * 9 + 10 > space then
      ""
    else
      s!"<g transform=\"translate({mid} {baseline})\">{lineLabel 0 0 label.caption}</g>"
  let condition :=
    if label.condition.isEmpty || label.condition.length * 7 + 18 > space then
      ""
    else
      text mid (if r.labelAbove then baseline - 22 else baseline + 22) s!"[{label.condition}]"
        "guard" 14
  s!"<g data-edge=\"{i}\"><path class=\"route-line\" d=\"{line} {tip}\"/>"
    ++ s!"<path class=\"hit\" stroke=\"none\" d=\"{line}\"/>{caption}{condition}</g>"

private def startMarker (y : Nat) :=
  s!"<circle cx=\"19\" cy=\"{y}\" r=\"6\" fill=\"#216960\"/>"
    ++ s!"<path d=\"M25 {y}H59m-8 -5l8 5 -8 5\"/>"

private def endMarker (p : Point) : String :=
  let x := p.x + stateWidth / 2
  s!"<g class=\"terminal\"><path d=\"M{x} {p.y}h35m-7 -4l7 4 -7 4\"/>"
    ++ s!"<circle cx=\"{x + 45}\" cy=\"{p.y}\" r=\"9\"/>"
    ++ s!"<circle cx=\"{x + 45}\" cy=\"{p.y}\" r=\"4\" fill=\"#216960\"/></g>"

def lifecycleSvg (life : Lifecycle Name) (labels : List Reading.TransitionLabel)
    : Option String := do
  let layout ← layered life (labels.all fun l => l.caption.isEmpty && l.condition.isEmpty)
  guard (layout.routes.length == labels.length)
  let nodes ← layout.states.mapM fun (name, p) => stateNode name p
  let edges := (layout.routes.zip labels).zipIdx.map fun ((r, label), i) => arrow i r label
  let drawing :=
    startMarker (layout.height / 2) ++ String.join edges ++ String.join nodes
      ++ String.join (layout.terminals.map endMarker)
  -- Opposing arrows and guards need the horizontal layout's separate label lanes.
  let canTranspose :=
    layout.width > layout.height && layout.routes.all (·.labelAbove)
      && labels.any (fun l => !l.caption.isEmpty)
      && labels.all (fun l => l.condition.isEmpty && l.caption.length ≤ 15)
  return canvas layout.width layout.height
    (if canTranspose then s!"<g class=\"tree\">{drawing}</g>" else drawing)

end Reglur.Diagram
