import Reglur.Reading

namespace Reglur.Authoring
open Lean Meta Elab Term Reading

private structure Choice where
  collection : Domain.Collection
  property : Name
  value : Name
  field : Name

private def Choice.template (c : Choice) : EntityRequirement :=
  .named c.collection.entity c.property c.value c.field

private def choices (collections : Array Domain.Collection) : MetaM (Array Choice) := do
  let env ← getEnv
  let mut result := #[]
  for col in collections do
    let mut numbers := #[]
    let mut values := #[]
    for field in getStructureFields env col.entity do
      let projection := col.entity ++ field
      let .forallE _ _ type _ := (← getConstInfo projection).type | continue
      if type.hasLooseBVars then continue
      let .const name [] ← whnfD type | continue
      if name == ``Nat then
        numbers := numbers.push projection
      else if ← isEnumType name then
        for ctor in (← getConstInfoInduct name).ctors do
          values := values.push (projection, ctor)
    for (property, value) in values do
      for field in numbers do
        result := result.push (⟨col, property, value, field⟩ : Choice)
  return result

private def Choice.proposition (c : Choice) (snapshot : Expr) (number : Nat) : MetaM Expr :=
  withLocalDeclD `item (mkConst c.collection.entity) fun item => do
    let rows := mkApp (mkConst c.collection.field) snapshot
    let inst ← mkAppOptM ``List.instMembership #[some (mkConst c.collection.entity)]
    let member ← mkAppOptM ``Membership.mem #[none, none, some inst, some rows, some item]
    let test ← mkEq (mkApp (mkConst c.property) item) (mkConst c.value)
    let claim ← mkEq (mkApp (mkConst c.field) item) (mkNatLit number)
    mkForallFVars #[item] (← mkArrow member (← mkArrow test claim))

-- A suggestion replaces only the string literal. Each edit unlocks the
-- choices for the next slot, without introducing names in the author's scope.
private def suggest (ref : Syntax) (input : String) (options : Array Choice) : MetaM Unit := do
  let mut best := 0
  let mut edits := #[]
  for option in options do
    let r := option.template
    let entity : EntityRequirement := { entity := r.entity }
    let property := { entity with property := r.property }
    let value := { property with value := r.value }
    for (stage, score) in [entity, property, value, r].zipIdx do
      let text := stage.sentence
      if text != r.sentence && input.startsWith (text.takeWhile (· != '{')).toString then continue
      if score < best then break
      if score > best then
        best := score
        edits := #[]
      if !edits.contains text then edits := edits.push text
      break
  unless edits.isEmpty do
    Lean.Meta.Tactic.TryThis.addSuggestions ref (edits.map fun s => { suggestion := .string s.quote })
      (origSpan? := some ref) (header := "Choose a sentence:")

/-- Start with `requirement% book ""` to fill a sentence from the snapshot. -/
elab "requirement% " snapshot:term:max sentence:str : term => do
  let book ← elabTermAndSynthesize snapshot none
  let type ← whnf (← inferType book)
  tryPostponeIfMVar type
  let some (.domain collections) := Domain.lookup (← getEnv) (type.constName?.getD .anonymous)
    | throwErrorAt snapshot "expected a snapshot tagged `@[domain]`"
  let options ← choices collections
  if options.isEmpty then
    throwErrorAt snapshot "no entity in `{type}` has both an enumeration field and a natural number field"
  let input := sentence.getString
  let digits := ((input.dropEnd 1).takeEndWhile Char.isDigit).toString
  let matchesFound := options.filter fun c => { c.template with number := digits }.sentence == input
  if matchesFound.size > 1 then
    throwErrorAt sentence "ambiguous requirement: {matchesFound.size} meanings in `{type}`"
  if let some c := matchesFound[0]? then
    if let some n := digits.toNat? then
      return ← c.proposition book n
  if options.any (fun c => input.startsWith (c.template.sentence.takeWhile (· != '{')).toString) then
    throwErrorAt sentence "finish the requirement with a natural number and a full stop, for example `0.`"
  suggest sentence input options
  throwErrorAt sentence "complete the requirement using the fields of `{type}`"

end Reglur.Authoring
