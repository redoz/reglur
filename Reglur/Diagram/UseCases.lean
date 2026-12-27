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

private def actor (role : String) (x y : Nat) :=
  s!"<circle cx=\"{x}\" cy=\"{y - 32}\" r=\"10\"/>"
    ++ s!"<path d=\"M{x} {y - 22}v30m-20 -20h40m-20 20l-16 21m16 -21l16 21\"/>"
    ++ text x (y + 53) role "role" 17 (limit := some 21)

-- Four cubic arcs with tangent handles about 69% of each half-axis
-- approximate the exponent-2.5 superellipse within half a percent.
private def superellipse (x y : Nat) :=
  s!"M{x} {y} c0 -18.6 44 -27 142 -27 s142 8.4 142 27 -44 27 -142 27 -142 -8.4 -142 -27 Z"

private def useCase (name : String) (x y : Nat) :=
  s!"<g class=\"request\"><path d=\"{superellipse x y}\" \
      fill=\"#e5f0e9\" stroke=\"#437e71\"/>"
    ++ text (x + 142) (y + 6) name "capability" 17 (limit := some 28) ++ "</g>"

namespace UseCases

private structure Goal where
  id : String
  title : String
  roles : List String
  links : List (String × String) := []
deriving Inhabited

private def goal (g : UseCase) : Goal :=
  let includes := g.includes.map fun child => ("include", child.id.toString)
  let extensions := g.extendsAt.map fun link => ("extend", link.base.id.toString)
  ⟨g.id.toString, g.title, (g.actors.map (·.role)).eraseDups, (includes ++ extensions).eraseDups⟩

-- Group goals by their first actor. Insert shared behaviour next to its first
-- caller, even when it has no actor of its own. Indices stay in declaration order.
private def rows (actors : List Actor) (goals : List Goal)
    : Array Nat × Array Nat × Nat := Id.run do
  let mut roles := #[]
  let mut levels := Array.replicate goals.length 0
  let mut top := 60
  let ids := goals.map (·.id)
  for i in [:actors.length + 1] do
    let mut pending :=
      goals.zipIdx.filterMap fun (g, j) => do
        guard (g.roles.head? == (actors[i]?).map (·.role))
        return j
    let mut row := #[]
    while let j :: rest := pending do
      pending := rest
      if levels[j]! != 0 then continue
      levels := levels.set! j 1
      row := row.push j
      let shared :=
        goals[j]!.links.filterMap fun (_, id) => do
          let k ← ids.findIdx? (· == id)
          guard goals[k]!.roles.isEmpty
          return k
      pending := shared ++ rest
    if i == actors.length && row.isEmpty then break
    let height := max (if i < actors.length then 132 else 0) (88 * row.size)
    if i < actors.length then roles := roles.push (top + height / 2)
    for j in row, n in [:row.size] do
      levels := levels.set! j (top + height / 2 + 88 * n - 44 * (row.size - 1))
    top := top + height
  return (roles, levels, top + 14)

private structure Arrow where
  kind : String
  source : Nat
  target : Nat
deriving BEq

private structure Route extends Arrow where
  start : Nat
  stop : Nat
  lane : Nat

-- Give each arrow its own attachment point. Non-overlapping spans can
-- share a lane; nested arrows use the outer lanes.
private def routes (levels : Array Nat) (arrows : List Arrow) : List Route := Id.run do
  let span := fun a : Arrow => (Int.ofNat levels[a.source]! - levels[a.target]!).natAbs
  let port := fun a : Arrow => fun i =>
    let others := arrows.filter fun b => b.source == i || b.target == i
    let height := fun b : Arrow => levels[if b.source == i then b.target else b.source]!
    let order := others.mergeSort fun b c => height b ≤ height c
    levels[i]! + (2 * order.idxOf a + 1) * 14 / order.length - 14
  let mut drawn : List Route := []
  for a in arrows.mergeSort (fun a b => span a ≤ span b) do
    let start := port a a.source
    let stop := port a a.target
    let overlaps :=
      drawn.filter fun r =>
        min start stop ≤ max r.start r.stop && min r.start r.stop ≤ max start stop
    let lane := (List.range overlaps.length).findIdx fun i => ! overlaps.any (·.lane == i)
    drawn := { a with start, stop, lane } :: drawn
  return drawn

private def laneCount (rs : List Route) := rs.foldl (fun n r => max n (r.lane + 1)) 0

private def specialization (x : Nat) (r : Route) :=
  let rail := x - 104 - r.lane * 18
  s!"<path data-specializes=\"{r.source} {r.target}\" d=\"M{x - 25} \
    {r.start}H{rail}V{r.stop}H{x - 39} \
    m0 -7l14 7-14 7Z\"/>"

private def dependency (right : Nat) (levels : Array Nat) (r : Route) :=
  let rail := right + 62 + r.lane * 104
  let offset := (Int.ofNat r.stop - levels[r.target]!).natAbs
  let tip := right - offset ^ 3 / 170
  let y := if r.start < r.stop then levels[r.source]! + 44 else levels[r.source]! - 44
  s!"<g data-{r.kind}=\"{r.source} {r.target}\"><path d=\"M{right - 14} \
      {r.start}H{rail}V{r.stop}H{tip}\" \
      stroke-dasharray=\"6 4\"/><path d=\"M{tip + 10} {r.stop - 6}l-10 6 10 6\"/>"
    ++ lineLabel rail (y + 5) s!"«{r.kind}»" 16 ++ "</g>"

private def drawing (system : String) (actors : List Actor) (goals : List Goal) : Json := Id.run do
  if goals.isEmpty then return .null
  let roles := actors.map (·.role)
  let ids := goals.map (·.id)
  let (centres, levels, height) := rows actors goals
  let parents :=
    routes centres <| actors.zipIdx.flatMap fun (a, i) =>
      a.specializes.eraseDups.map fun parent => ⟨"specializes", i, roles.idxOf parent.role⟩
  let links :=
    routes levels <| goals.zipIdx.flatMap fun (g, i) =>
      g.links.map fun (kind, target) => ⟨kind, i, ids.idxOf target⟩
  let x := 104 + 18 * laneCount parents
  let left := if roles.isEmpty then 8 else x + 136
  let start := left + 52
  let width := start + 344 + 104 * laneCount links
  let mut svg :=
    cardBody left 6 (width - left - 8) (height - 12)
      ++ heading left 6 (width - left - 8) 44 system 18 (some 40)
  for a in parents do
    svg := svg ++ specialization x a
  for role in roles, i in [:roles.length] do
    svg := svg ++ s!"<g data-actor=\"{i}\">" ++ actor role x centres[i]! ++ "</g>"
  for r in links do
    svg := svg ++ dependency (start + 284) levels r
  for g in goals, i in [:goals.length] do
    for role in g.roles do
      let j := roles.idxOf role
      svg :=
        svg ++ s!"<path data-pursues=\"{j} {i}\" d=\"M{x + 25} {centres[j]!}H{x + 86}L{start} \
          {levels[i]!}\"/>"
    svg := svg ++ s!"<g data-goal=\"{i}\">" ++ useCase g.title start levels[i]! ++ "</g>"
  return Json.mkObj [
    ("system", system), ("actors", toJson roles), ("goals", toJson ids),
    ("goalBounds", toJson (levels.map fun y => #[start, y - 27, 284, 54])),
    ("width", toJson width), ("height", toJson height), ("svg", canvas width height svg)
  ]

def overview (system : String) (catalog : Array Json) (model : UseCase.Model) : Json :=
  if model.goals.isEmpty then
    let requests := catalog.toList.filterMap capability
    let roles := (requests.map (·.role)).eraseDups.map fun role => Actor.mk role []
    drawing system roles (requests.map fun r => ⟨r.declaration, r.action, [r.role], []⟩)
  else
    drawing system model.actors (model.goals.map goal)

end UseCases

-- Report consumers can also request the standalone view of a single role.
private def roleView (system role : String) (group : List Capability) (parents : List String) :=
  let view :=
    UseCases.drawing system [⟨role, []⟩] (group.map fun r => ⟨r.declaration, r.action, [role], []⟩)
  Json.mkObj [
    ("role", role), ("system", system), ("requests", toJson group), ("specializes", toJson parents),
    ("svg", view.getObjValD "svg")
  ]

def useCases (system : String) (catalog : Array Json) (model : UseCase.Model)
    : List Json := Id.run do
  if !model.goals.isEmpty then
    return model.actors.map fun actor =>
      let roles := actor.roles
      let group :=
        model.goals.filterMap fun goal => do
          guard (goal.actors.any fun a => roles.contains a.role)
          return Capability.mk actor.role goal.title goal.id.toString
      roleView system actor.role group (actor.specializes.map (·.role))
  let requests := catalog.toList.filterMap capability
  return (requests.map Capability.role).eraseDups.map fun (role : String) =>
    roleView system role (requests.filter (·.role == role)) []

private def dependency (goal target : UseCase) (kind : String) :=
  canvas 720 76 <|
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
    ("intent", goal.intent),
    ("preconditions", toJson (goal.preconditions.map Name.toString)),
    ("success", toJson (goal.success.map Name.toString)),
    ("guarantees", toJson (goal.guarantees.map Name.toString)),
    ("requirements", toJson (goal.requirements.map Name.toString)),
    ("points", toJson goal.extensionPoints), ("links", toJson (includes ++ extensions))
  ]

end Reglur.Diagram
