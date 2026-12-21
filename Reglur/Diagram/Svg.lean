import Reglur.Diagram.Layered
import Reglur.Reading.Transitions

/-! Standalone lifecycle illustrations. The SVG carries its print styling;
    HTML adds theme colours and interaction by declared edge index. -/
namespace Reglur.Diagram

open Lean

private def escape (s : String) : String :=
  ((s.replace "&" "&amp;").replace "<" "&lt;").replace ">" "&gt;"

private def text (x y : Nat) (s : String) (kind : String) (size : Nat) :=
  s!"<text class=\"{kind}\" x=\"{x}\" y=\"{y}\" font-size=\"{size}\" fill=\"#203c3b\" stroke=\"none\">{escape s}</text>"

private def stateNode (initial : Bool) (name : Name) (p : Point) : Option String := do
  let label := (Reading.words name).capitalize
  guard (label.length ≤ 12)
  let fill := if initial then "#e3eee8" else "#ffffff"
  let x := p.x - stateWidth/2
  let y := p.y - stateHeight/2
  return s!"<rect x=\"{x}\" y=\"{y}\" width=\"{stateWidth}\" height=\"{stateHeight}\" rx=\"12\" fill=\"{fill}\"/>" ++
    text p.x (p.y+6) label "state-label" (if label.length > 10 then 15 else 18)

private def arrow (i : Nat) (r : Route) (label : Reading.TransitionLabel) : String :=
  let ⟨x,y⟩ := r.left
  let ⟨endX,rail⟩ := r.right
  let control := x + r.bend/2
  let line := s!"M{x} {y} C{control} {y} {control} {rail} {x+r.bend} {rail} H{endX}"
  let tip := if r.forward then s!"M{endX-8} {rail-5}l8 5 -8 5" else s!"M{x+8} {y-5}l-8 5 8 5"
  let space := endX - x - r.bend
  let mid := endX - space/2
  let baseline := if r.labelAbove then rail-13 else rail+26
  let caption := if label.caption.isEmpty || label.caption.length*9+10 > space then ""
    else text mid baseline label.caption "edge-label" 16
  let condition := if label.condition.isEmpty || label.condition.length*7+18 > space then ""
    else text mid (if r.labelAbove then baseline-22 else baseline+22) s!"[{label.condition}]" "guard" 14
  s!"<g data-edge=\"{i}\"><path class=\"route-line\" d=\"{line} {tip}\"/>" ++
    s!"<path class=\"hit\" stroke=\"none\" d=\"{line}\"/>{caption}{condition}</g>"

private def startMarker (y : Nat) :=
  s!"<circle cx=\"19\" cy=\"{y}\" r=\"6\" fill=\"#216960\"/>" ++
  s!"<path d=\"M25 {y}H59m-8 -5l8 5 -8 5\"/>"

private def endMarker (layout : Layout) : String := Id.run do
  let ys : List Nat := layout.terminals.map Point.y
  let some low := ys.min? | return ""
  let some high := ys.max? | return ""
  let y := (low+high)/2
  let join := layout.width-42
  let lines := String.join (ys.map fun v => s!"M{layout.width-60} {v}H{join}")
  return s!"<path d=\"{lines}M{join} {low}V{high}M{join} {y}h17m-7 -4l7 4 -7 4\"/>" ++
    s!"<circle cx=\"{layout.width-15}\" cy=\"{y}\" r=\"9\"/>" ++
    s!"<circle cx=\"{layout.width-15}\" cy=\"{y}\" r=\"4\" fill=\"#216960\"/>"

def lifecycleSvg (life : Lifecycle Name) (labels : List Reading.TransitionLabel) : Option String := do
  let layout ← layered life
  guard (layout.routes.length == labels.length)
  let nodes ← layout.states.mapM fun (name, p) => stateNode (name == life.initial) name p
  let edges := (layout.routes.zip labels).zipIdx.map fun ((r, label), i) => arrow i r label
  return s!"<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 {layout.width} {layout.height}\" " ++
    "font-family=\"Libertinus Serif\" text-anchor=\"middle\" stroke=\"#216960\" stroke-width=\"1.6\" " ++
    "stroke-linecap=\"round\" stroke-linejoin=\"round\" fill=\"none\">" ++
    startMarker (layout.height/2) ++ String.join edges ++ String.join nodes ++ endMarker layout ++ "</svg>"

end Reglur.Diagram
