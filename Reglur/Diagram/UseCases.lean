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
  let .str role := entry.getObjValD "requesterRole"
    | none
  let .str title := entry.getObjValD "title"
    | none
  let .str id := entry.getObjValD "id"
    | none
  return ⟨role, (Reading.words (Name.mkSimple title)).capitalize, id⟩

private def actor (role : String) (y : Nat) :=
  s!"<circle cx=\"104\" cy=\"{y - 32}\" r=\"10\"/>"
    ++ s!"<path d=\"M104 {y - 22}v30m-20 -20h40m-20 20l-16 21m16 -21l16 21M129 {y}H208\"/>"
    ++ text 104 (y + 53) role "role" 17

-- Four cubic arcs with tangent handles about 69% of each half-axis
-- approximate the exponent-2.5 superellipse within half a percent.
private def superellipse (y : Nat) :=
  s!"M310 {y} c0 -18.6 44 -27 142 -27 s142 8.4 142 27 -44 27 -142 27 -142 -8.4 -142 -27 Z"

private def useCase (name : String) (origin y : Nat) :=
  s!"<path d=\"M208 {origin}L310 {y}\"/>"
    ++ s!"<g class=\"request\"><path d=\"{superellipse y}\" \
      fill=\"#e5f0e9\" stroke=\"#437e71\"/>"
    ++ text 452 (y + 6) name "capability" 17 ++ "</g>"

private def drawRole (system role : String) (actions : List String) : Option String := do
  guard (role.length ≤ 18 && system.length ≤ 38 && actions.length ≤ 7)
  guard (actions.all fun name => name.length ≤ 26)
  let height := max 192 (70 + 78 * actions.length)
  let center := height / 2 + 8
  let boundary := cardBody 242 6 418 (height - 12)
  let cases :=
    actions.zipIdx.map fun (name, i) =>
      useCase name center (center + 23 + 78 * i - 39 * (actions.length - 1))
  return canvas 672 height <|
    boundary ++ heading 242 6 418 44 system 18 ++ actor role center ++ String.join cases

/--
One compact view per role. The list also supplies an accessible text
alternative when a role has too many requests for a single figure.
-/
def useCases (system : String) (catalog : Array Json) : List Json := Id.run do
  let requests := catalog.toList.filterMap capability
  return (requests.map Capability.role).eraseDups.map fun (role : String) =>
    let group := requests.filter (·.role == role)
    Json.mkObj [
      ("role", role), ("system", system), ("requests", toJson group),
      ("svg", toJson (drawRole system role (group.map (·.action))))
    ]

end Reglur.Diagram
