import Reglur.Domain

/-! A projection identifies one relationship in a specific observer's snapshot.
    No matching by field spelling or by the shape of an example record. -/
namespace Reglur.Reading

open Lean Meta

structure ObjectProjection where
  observer : String
  relationship : String
  source : String
  sources : String
  sourceKey : String
  foreignKey : String
  target : String
  targets : String
  targetKey : String
  states : List String
  amounts : List String
deriving ToJson, FromJson

private def keyReference (env : Environment) (rel : Name) (source target : Domain.Collection) :
    Option Name := do
  let some (.defnInfo d) := env.find? rel | none
  let .lam _ _ (.lam _ _ body _) _ := d.value | none
  let_expr Eq _ left right := body | none
  let targetId := mkApp (mkConst target.key) (mkBVar 0)
  let other ← if right == targetId then some left else if left == targetId then some right else none
  let .app (.const field _) (.bvar 1) := other | none
  guard (field.getPrefix == source.entity && (env.getProjectionFnInfo? field).isSome)
  return field

private def scalarKey (field : Name) : MetaM Bool := do
  forallTelescope (← getConstInfo field).type fun _ type => do
    let type ← whnf type
    return type.isConstOf ``String || type.isConstOf ``Nat

def objectProjections (rel source target : Name) (views : Array (String × Name)) :
    MetaM (List ObjectProjection) := do
  let env ← getEnv
  let mut states := []
  for (_, decl) in Domain.registry.getState env do
    if let .lifecycle field := decl then
      if field.getPrefix == source then states := field.getString! :: states
  if states.isEmpty || source == target then return []
  let mut amounts := []
  for field in getStructureFields env source do
    let .forallE _ _ (.const type _) _ := (← getConstInfo (source ++ field)).type | continue
    if type.getString! == "EuroCents" then amounts := field.getString! :: amounts
  let mut results := []
  for (observer, view) in views do
    let some (.domain collections) := Domain.lookup env view | continue
    let some a := collections.find? (·.entity == source) | continue
    let some b := collections.find? (·.entity == target) | continue
    let some field := keyReference env rel a b | continue
    unless (← scalarKey a.key) && (← scalarKey b.key) do continue
    let projection : ObjectProjection := {
      observer, relationship := rel.getString!, source := source.getString!,
      sources := a.field.getString!, sourceKey := a.key.getString!, foreignKey := field.getString!,
      target := target.getString!, targets := b.field.getString!, targetKey := b.key.getString!,
      states := states.reverse.eraseDups, amounts := amounts.reverse }
    results := projection :: results
  return results.reverse

end Reglur.Reading
