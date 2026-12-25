import Reglur.Reading

namespace Reglur.Authoring
open Lean Meta Elab Term Reading

private inductive Target where
  | number (field : Name)
  | comparison (field other : Name)
  | response (answer : Expr) (value : Name)

private structure Choice where
  collection : Option Domain.Collection
  property : Name
  value : Name
  target : Target
  prohibited : Bool

private def Choice.template (c : Choice) : EntityRequirement :=
  let (label, expected) :=
    match c.target with
    | .number field => (words field, "{number}")
    | .comparison field other => (words field, "the " ++ words other)
    | .response _ value => ("response", (words value).capitalize)
  {
    entity := c.collection.map (words ·.entity) |>.getD ""
    property := words c.property
    value := (words c.value).capitalize
    field := label
    prohibited := c.prohibited
    expected
  }

private def choices
    (record : Name) (collection : Option Domain.Collection)
    (response : Option (Expr × Name) := none)
    : MetaM (Array Choice) := do
  let env ← getEnv
  let mut result := #[]
  let mut numbers := #[]
  let mut values := #[]
  for field in getStructureFields env record do
    let projection := record ++ field
    let .forallE _ _ type _ := (← getConstInfo projection).type
      | continue
    if type.hasLooseBVars then continue
    let .const name [] ← whnfD type
      | continue
    if name == ``Nat then
      numbers := numbers.push (projection, type)
    else if ← isEnumType name then
      for ctor in (← getConstInfoInduct name).ctors do
        values := values.push (projection, ctor)
  let mut targets := #[]
  if let some (answer, type) := response then
    for ctor in (← getConstInfoInduct type).ctors do
      targets := targets.push (Target.response answer ctor)
  else
    for (field, type) in numbers do
      targets := targets.push (.number field)
      if collection.isNone then
        for (other, otherType) in numbers do
          if other != field && type == otherType then
            targets := targets.push (.comparison field other)
  for (property, value) in values do
    for prohibited in [false, true] do
      for target in targets do
        result := result.push (⟨collection, property, value, target, prohibited⟩ : Choice)
  return result

private def Choice.proposition (c : Choice) (snapshot : Expr) (digits : String) : MetaM Expr := do
  let conditional (item : Expr) := do
    let test ← mkEq (mkApp (mkConst c.property) item) (mkConst c.value)
    let project := fun name => mkApp (mkConst name) item
    let (lhs, rhs) ←
      match c.target with
      | .response answer value => pure (answer, Lean.mkConst value)
      | .comparison field other => pure (project field, project other)
      | .number field => do
        let some n := digits.toNat?
          | throwError "expected a natural number"
        pure (project field, mkNatLit n)
    let claim ← if c.prohibited then mkAppM ``Ne #[lhs, rhs] else mkEq lhs rhs
    mkArrow test claim
  let some col := c.collection
    | return ← conditional snapshot
  withLocalDeclD `item (mkConst col.entity) fun item => do
    let rows := mkApp (mkConst col.field) snapshot
    let inst ← mkAppOptM ``List.instMembership #[some (mkConst col.entity)]
    let member ← mkAppOptM ``Membership.mem #[none, none, some inst, some rows, some item]
    mkForallFVars #[item] (← mkArrow member (← conditional item))

private def offer (ref : Syntax) (edits : Array String) : MetaM Unit := do
  unless edits.isEmpty do
    Lean.Meta.Tactic.TryThis.addSuggestions ref
      (edits.map fun s => { suggestion := .string s.quote }) (origSpan? := some ref)
      (header := "Choose a sentence:")

-- A suggestion replaces only the string literal. Each edit unlocks the
-- choices for the next slot, without introducing names in the author's scope.
private def suggest (ref : Syntax) (input : String) (options : Array Choice) : MetaM Unit := do
  let mut best := 0
  let mut edits := #[]
  for option in options do
    let r := option.template
    let response := option.target matches .response ..
    let entity : EntityRequirement := {
      entity := r.entity
      field := if response then "response" else "{field}"
      expected := if response then "{response}" else "{number}"
    }
    let property := { entity with property := r.property }
    let value := { property with value := r.value }
    let stages :=
      if response then [
        property.sentence, value.sentence true, { value with prohibited := r.prohibited }.sentence,
        r.sentence
      ]
      else
        (if option.collection.isSome then [entity.sentence] else [])
          ++ [property.sentence, value.sentence, r.sentence true, r.sentence]
    for (text, score) in stages.zipIdx do
      if score + 1 < stages.length && input.startsWith (text.takeWhile (· != '{')).toString then
        continue
      if score < best then break
      if score > best then
        best := score
        edits := #[]
      if ! edits.contains text then edits := edits.push text
      break
  offer ref edits

private def transition (before after : Expr) (record : Name) (sentence : StrLit)
    : TermElabM Expr := do
  let env ← getEnv
  let fields := (getStructureFields env record).map (record ++ ·)
  -- Only offer calculations the reader can explain, not arbitrary unary functions.
  let totals : Array Name :=
    match Domain.lookup env record with
    | some (.domain _) =>
      env.constants.fold
        (fun (names : Array Name) (name : Name) (info : ConstantInfo) =>
          if name.getPrefix == record && !name.isInternal && info.levelParams.isEmpty
              && ((calculatedTerm env name).bind (·.explanation)).isSome then
            names.push name
          else
            names)
        (#[] : Array Name)
    | _ => #[]
  let mut edits := #[]
  let mut found := #[]
  for name in fields ++ totals.qsort Name.lt do
    let .forallE _ (.const owner _) result _ := (← getConstInfo name).type
      | continue
    if owner != record || result.hasLooseBVars then continue
    let mut changes := #[Change.unchanged]
    if (← whnfD result).isConstOf ``Nat then
      changes := changes ++ #[.nonIncreasing, .nonDecreasing]
    for change in changes do
      let text := change.sentence name
      if ! edits.contains text then edits := edits.push text
      if text == sentence.getString then found := found.push (name, change)
  if found.size > 1 then
    throwErrorAt sentence "ambiguous requirement: {found.size} meanings in `{record}`"
  let some (name, change) := found[0]?
    | do
      offer sentence edits
      throwErrorAt sentence "choose a change to a field or calculated value of `{record}`"
  let old := mkApp (mkConst name) before
  let new := mkApp (mkConst name) after
  match change with
  | .unchanged => mkEq new old
  | .nonIncreasing => return mkNatLE new old
  | .nonDecreasing => return mkNatLE old new

/--
Start with `requirement% book ""` for an invariant, `requirement% request response ""`
for a decision, or `requirement% before after ""` for a transition.
-/
elab "requirement% " snapshot:term:max second:(ident)? sentence:str : term => do
  let book ← elabTermAndSynthesize snapshot none
  let type ← whnf (← inferType book)
  tryPostponeIfMVar type
  let some record := type.constName?
    | throwErrorAt snapshot "expected a record or domain snapshot"
  let mut response := none
  if let some second := second then
    let other ← elabTermAndSynthesize second none
    let otherType ← whnf (← inferType other)
    if ← isDefEq type otherType then return ← transition book other record sentence
    if let .const name [] := otherType then
      if ← isEnumType name then response := some (other, name)
    if response.isNone then
      throwErrorAt second
        "both views must have the same type; expected `{type}`, found `{otherType}`"
  let options ←
    match response, Domain.lookup (← getEnv) record with
    | none, some (.domain collections) => do
      pure (← collections.mapM fun col => choices col.entity (some col)).flatten
    | _, _ => choices record none response
  if options.isEmpty then
    if response.isSome then throwErrorAt snapshot "expected an enumeration field in `{type}`"
    throwErrorAt snapshot
      "no record in `{type}` has both an enumeration field and a natural number field"
  let input := sentence.getString
  let digits := ((input.dropEnd 1).takeEndWhile Char.isDigit).toString
  let matchesFound :=
    options.filter fun c =>
      if c.target matches .number _ then
        !digits.isEmpty && { c.template with expected := digits }.sentence == input
      else
        c.template.sentence == input
  if matchesFound.size > 1 then
    throwErrorAt sentence "ambiguous requirement: {matchesFound.size} meanings in `{type}`"
  if let some c := matchesFound[0]? then
    return ← withRef sentence <| c.proposition book digits
  if options.any (fun c =>
      (c.target matches .number _) && Id.run do
        let start := (c.template.sentence.takeWhile (· != '{')).toString
        return input.startsWith start && !(input.startsWith (start ++ "the "))) then
    throwErrorAt sentence
      "finish the requirement with a natural number and a full stop, for example `0.`"
  suggest sentence input options
  throwErrorAt sentence "complete the requirement using the fields of `{type}`"

end Reglur.Authoring
