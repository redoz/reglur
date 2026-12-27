import Lean

namespace Reglur
open Lean

/-- A role outside the system. A specialised role shares its parents' use cases. -/
structure Actor where
  role : String
  specializes : List Actor := []
deriving BEq, Repr

def Actor.roles : Actor → List String
  | ⟨role, parents⟩ => role :: parents.attach.flatMap fun parent => parent.val.roles
decreasing_by
  have := List.sizeOf_lt_of_mem parent.property
  simp
  omega

structure Extension (α : Type) where
  base : α
  point : String
  condition : String
deriving BEq, Repr

/--
Declare a goal once. Cite rules and laws by name. Scenarios name the goals
they illustrate, so the goal can stand on its own before any steps are written.
-/
structure UseCase where
  title : String
  actors : List Actor := []
  intent : String := ""
  preconditions : List Name := []
  success : List Name := []
  guarantees : List Name := []
  requirements : List Name := []
  includes : List UseCase := []
  extensionPoints : List String := []
  extendsAt : List (Extension UseCase) := []
  id : Name := by exact decl_name%
deriving BEq, Repr

namespace UseCase

-- Visit roots in book order, then shared declarations in first-reference order.
private def collect [BEq α] (roots : List α) (key : α → String) (children : α → List α)
    : Except String (List α) := do
  let mut pending := roots.toArray
  let mut seen := {}
  let mut result := #[]
  let mut i := 0
  while let some item := pending[i]? do
    i := i + 1
    let name := key item
    if name.trimAscii.isEmpty then throw "an actor or use case needs a name"
    if let some previous := (seen : Std.HashMap String α)[name]? then
      unless previous == item do
        throw s!"conflicting declarations for {name}"
      continue
    seen := seen.insert name item
    result := result.push item
    pending := pending ++ (children item).toArray
  return result.toList

structure Model where
  goals : List UseCase
  actors : List Actor

def resolve (roots : List UseCase) (catalog : Array Json) : Except String Model := do
  let goals ← collect roots (·.id.toString) fun g => g.includes ++ g.extendsAt.map (·.base)
  let actors ← collect (goals.flatMap (·.actors)) (·.role) (·.specializes)
  let kinds := ["rule", "invariant", "transition"]
  for goal in goals do
    if goal.id.isAnonymous || goal.title.trimAscii.isEmpty then
      throw "a use case needs a declaration name and a title"
    if catalog.any (·.getObjValD "id" == .str goal.id.toString) then
      throw s!"{goal.id} already identifies a declaration in this book"
    let clauses := goal.preconditions ++ goal.success ++ goal.guarantees ++ goal.requirements
    if goal.intent.trimAscii.isEmpty && clauses.isEmpty && goal.includes.isEmpty then
      throw s!"{goal.id} needs intent, requirements or an included use case"
    for name in clauses do
      unless catalog.any (fun x =>
          x.getObjValD "id" == .str name.toString
            && kinds.contains ((x.getObjValD "kind").getStr?.toOption.getD "")) do
        throw s!"{goal.id}: {name} is not a requirement in this book"
    if goal.extensionPoints.any (·.trimAscii.isEmpty)
        || goal.extensionPoints.eraseDups != goal.extensionPoints then
      throw s!"{goal.id} needs distinct, nonblank extension points"
    for ext in goal.extendsAt do
      unless ext.base.extensionPoints.contains ext.point do
        throw s!"{goal.id}: {ext.base.id} has no extension point '{ext.point}'"
      if ext.condition.trimAscii.isEmpty then
        throw s!"{goal.id}: state when the extension applies at '{ext.point}'"
  for item in catalog do
    if item.getObjValD "kind" != .str "scenario" then continue
    let .arr targets := item.getObjValD "goals"
      | continue
    for target in targets do
      unless goals.any (fun goal => target == .str goal.id.toString) do
        throw s!"{item.getObjValD "id"} illustrates {target}, a use case outside this book"
  return ⟨goals, actors⟩

end UseCase
end Reglur
