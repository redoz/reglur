import Reglur.Diagram.Canvas
import Reglur.Reading.Model

namespace Reglur.Diagram

open Lean

structure Capability where
  role : String
  action : String
  declaration : String
deriving ToJson

private def capability (entry : Json) : Option Capability := do
  guard (entry.getObjValD "kind" == .str "action")
  let .str role := entry.getObjValD "requesterRole" | none
  let .str title := entry.getObjValD "title" | none
  let .str id := entry.getObjValD "id" | none
  return ⟨role, (Reading.words (Name.mkSimple title)).capitalize, id⟩

private def actor (role : String) (y : Nat) :=
  s!"<circle cx=\"88\" cy=\"{y-32}\" r=\"10\"/>" ++
  s!"<path d=\"M88 {y-22}v30m-20 -20h40m-20 20l-16 21m16 -21l16 21\"/>" ++
  text 88 (y+53) role "role" 17

private def useCase (name : String) (origin y : Nat) :=
  s!"<path d=\"M113 {origin}L310 {y}\"/>" ++
  s!"<g class=\"request\"><ellipse cx=\"452\" cy=\"{y}\" rx=\"142\" ry=\"27\" fill=\"#e3eee8\"/>" ++
  text 452 (y+6) name "capability" 17 ++ "</g>"

private def drawRole (system role : String) (actions : List String) : Option String := do
  guard (role.length ≤ 18 && system.length ≤ 38 && actions.length ≤ 7)
  guard (actions.all fun name => name.length ≤ 26)
  let height := max 192 (70 + 78*actions.length)
  let center := height/2+8
  let boundary := s!"<rect x=\"242\" y=\"6\" width=\"418\" height=\"{height-12}\" rx=\"10\"/>"
  let cases := actions.zipIdx.map fun (name,i) =>
    useCase name center (center+23+78*i-39*(actions.length-1))
  return canvas 672 height <| boundary ++ text 451 40 system "system" 19 ++
    actor role center ++ String.join cases

/-- One compact view per role. The list also supplies an accessible text
    alternative when a role has too many requests for a single figure. -/
def useCases (system : String) (catalog : Array Json) : List Json := Id.run do
  let requests := catalog.toList.filterMap capability
  return (requests.map Capability.role).eraseDups.map fun (role : String) =>
    let group := requests.filter (·.role == role)
    Json.mkObj [("role", role), ("system", system), ("requests", toJson group),
      ("svg", toJson (drawRole system role (group.map (·.action))))]

end Reglur.Diagram
