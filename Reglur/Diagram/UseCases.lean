import Reglur.Diagram.Canvas
import Reglur.Reading.Model
import Reglur.UseCase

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
private def superellipse (x y : Nat) :=
  s!"M{x} {y} c0 -18.6 44 -27 142 -27 s142 8.4 142 27 -44 27 -142 27 -142 -8.4 -142 -27 Z"

private def useCase (name : String) (x y : Nat) :=
  s!"<g class=\"request\"><path d=\"{superellipse x y}\" \
      fill=\"#e5f0e9\" stroke=\"#437e71\"/>"
    ++ text (x + 142) (y + 6) name "capability" 17 ++ "</g>"

private def drawRole (system role : String) (actions : List String) : Option String := do
  guard (role.length ≤ 18 && system.length ≤ 38 && actions.length ≤ 7)
  guard (actions.all fun name => name.length ≤ 26)
  let height := max 192 (70 + 78 * actions.length)
  let center := height / 2 + 8
  let boundary := cardBody 242 6 418 (height - 12)
  let cases :=
    actions.zipIdx.map fun (name, i) =>
      let y := center + 23 + 78 * i - 39 * (actions.length - 1)
      s!"<path d=\"M208 {center}L310 {y}\"/>" ++ useCase name 310 y
  return canvas 672 height <|
    boundary ++ heading 242 6 418 44 system 18 ++ actor role center ++ String.join cases

/--
One compact view per role. The list also supplies an accessible text
alternative when a role has too many requests for a single figure.
-/
private def roleView (system role : String) (group : List Capability) (parents : List String) :=
  Json.mkObj [
    ("role", role), ("system", system), ("requests", toJson group), ("specializes", toJson parents),
    ("svg", toJson (drawRole system role (group.map (·.action))))
  ]

def useCases (system : String) (catalog : Array Json) (model : UseCase.Model)
    : List Json := Id.run do
  if !model.goals.isEmpty then
    return model.actors.filterMap fun actor => do
      let roles := actor.roles
      let group :=
        model.goals.filterMap fun goal => do
          guard (goal.actors.any fun a => roles.contains a.role)
          return Capability.mk actor.role goal.title goal.id.toString
      guard !group.isEmpty
      return roleView system actor.role group (actor.specializes.map (·.role))
  let requests := catalog.toList.filterMap capability
  return (requests.map Capability.role).eraseDups.map fun (role : String) =>
    roleView system role (requests.filter (·.role == role)) []

private def dependency (goal target : UseCase) (kind : String) : Option String := do
  guard (goal.title.length ≤ 26 && target.title.length ≤ 26)
  return canvas 720 76 <|
    useCase goal.title 10 38 ++ useCase target.title 426 38
      ++ "<path d=\"M294 38H426\" stroke-dasharray=\"6 4\"/><path d=\"M416 32l10 6-10 6\"/>"
      ++ lineLabel 360 32 s!"«{kind}»" 17

def goalEntry (goal : UseCase) : Json :=
  let link := fun (target : UseCase) (kind : String) =>
    Json.mkObj [
      ("target", target.id.toString), ("kind", kind), ("svg", toJson (dependency goal target kind))
    ]
  let includes := goal.includes.eraseDups.map (link · "include")
  let extensions :=
    goal.extendsAt.eraseDups.map fun ext =>
      (link ext.base "extend").mergeObj
        (Json.mkObj [("point", ext.point), ("condition", ext.condition)])
  Json.mkObj [
    ("kind", "useCase"), ("id", goal.id.toString), ("title", goal.title),
    ("actors", toJson (goal.actors.map (·.role)).eraseDups),
    ("behaviour", toJson (goal.behaviour.map Name.toString).eraseDups),
    ("points", toJson goal.extensionPoints), ("links", toJson (includes ++ extensions))
  ]

end Reglur.Diagram
