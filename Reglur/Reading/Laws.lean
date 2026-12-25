import Reglur.Reading.Expressions

/-! Read invariants on a snapshot and transitions between two snapshots. -/

namespace Reglur.Reading

open Lean Meta
open Recognize

private def eachEntity (entity : Name) : Meaning := {
  term := words entity
  declaration := entity
  preceding := "For each "
}

-- Under both inner binders, #0 is the related record and #1 the outer record.
private def sharedField (env : Environment) (claim : Expr) : Option String := do
  let_expr Eq _ lhs rhs := claim
    | none
  let left ← fieldOf env (mkBVar 0) lhs
  let right ← fieldOf env (mkBVar 1) rhs
  guard (left.getString! == right.getString!)
  return words left

private partial def sharedFields (env : Environment) (claim : Expr) : Option (List String) := do
  if claim.isAppOf ``And then
    let_expr And first rest := claim
      | none
    return (← sharedFields env first) ++ (← sharedFields env rest)
  return [← sharedField env claim]

-- An equivalence determines existence, not uniqueness. The universal clause
-- must cover the very same collection and relationship as the existential.
private def relatedRecords
    (env : Environment) (book : Expr) (outer : Domain.Collection) (body : Expr)
    : Option Clauses := do
  let_expr And existence agreement := body
    | none
  let_expr Iff test witness := existence
    | none
  let (property, value) ← equality env test
  let condition := words (← fieldOf env (mkBVar 0) property)
  let label ← enumValue env value
  let_expr Exists _ predicate := witness
    | none
  let .lam _ _ pair _ := predicate
    | none
  let_expr And membership link := pair
    | none
  let inner ← collection env book (← memberOf membership (mkBVar 0))
  let .app (.app (.const relation _) source) target := link
    | none
  guard (source == mkBVar 0 && target == mkBVar 1)
  let some (.relationship fromType toType _ _) := Domain.lookup env relation
    | none
  guard (fromType == inner.entity && toType == outer.entity)
  let some (.defnInfo info) := env.find? relation
    | none
  let .lam _ _ (.lam _ _ definition _) _ := info.value
    | none
  let key ← sharedField env (definition.instantiateRev #[source, target])
  let .forallE _ _ rest _ := agreement
    | none
  let (rows, rest) ← implication rest
  let (matchTest, fields) ← implication rest
  guard (rows == membership && matchTest == link)
  let names := enumerate (← sharedFields env fields)
  let item := words outer.entity
  let other := words inner.entity
  return [{
    when := s!"For each {item}"
    requirements := [
      s!"If the {condition} is {label}, at least one {other} must have the same {key} as the \
        {item}.",
      s!"For any other {condition}, there must be no {other} with that {key}.",
      s!"Every {other} with that {key} must match the {item}’s {names}."
    ]
    meaning := some (eachEntity outer.entity)
  }]

/--
The slots in a conditional requirement. The editor fills these
from the snapshot; the reader recovers them from the checked expression.
-/
structure EntityRequirement where
  entity : String := "{entity}"
  property : String := "{property}"
  value : String := "{value}"
  field : String := "{field}"
  expected : String := "{number}"
  prohibited : Bool := false

def EntityRequirement.condition (r : EntityRequirement) : String :=
  if r.entity.isEmpty then
    s!"If the {r.property} is {r.value}"
  else
    s!"For each {r.entity} with {r.property} {r.value}"

def EntityRequirement.obligation (r : EntityRequirement) (pending := false) : String :=
  let action :=
    if pending then
      "{obligation}"
    else
      (if r.prohibited then "not be " else "be ") ++ r.expected
  s!"The {r.field} must {action}."

def EntityRequirement.sentence (r : EntityRequirement) (pending := false) : String :=
  r.condition ++ ", " ++ (r.obligation pending).decapitalize

private def fieldRequirement (env : Environment) (item claim : Expr) (response : Option Expr)
    : Option EntityRequirement := do
  let (left, right, prohibited) ←
    match_expr (meta := false) claim with
    | Eq _ field amount => some (field, amount, false)
    | Ne _ field amount => some (field, amount, true)
    | _ => none
  let (field, amount) := fieldFirst env left right
  let (label, expected) ←
    if let some answer := response then
      guard (field == answer)
      pure ("response", ← enumValue env amount)
    else do
      let label := words (← fieldOf env item field)
      if let some other := fieldOf env item amount then
        pure (label, s!"the {words other}")
      else
        let_expr OfNat.ofNat _ n inst := amount
          | none
        guard (inst.isAppOf ``instOfNatNat)
        pure (label, toString (← n.rawNatLit?))
  return { field := label, expected, prohibited }

def Recognize.conditional
    (env : Environment) (item test claim : Expr) (entity : Option Name)
    (response : Option Expr := none)
    : Option Clauses := do
  let (property, value) ← equality env test
  let requirement ← fieldRequirement env item claim response
  let r := {
    requirement with
    entity := entity.map words |>.getD ""
    property := words (← fieldOf env item property)
    value := ← enumValue env value
  }
  let outcome :=
    if response.isSome && !r.prohibited then
      some (ResponseCondition.mk [s!"The {r.property} is {r.value}"] false r.expected)
    else
      none
  return [{
    when := r.condition
    requirements := [r.obligation]
    meaning := entity.map eachEntity
    outcome
  }]

private def listBound (env : Environment) (book body : Expr) : Option Clauses := do
  let_expr LE.le _ inst count limit := body
    | none
  guard (inst.isConstOf ``instLENat)
  let_expr List.length _ items := count
    | none
  let field ← fieldOf env book items
  let bound ← fieldOf env book limit
  let line := s!"The number of entries in the {words field} list must not exceed the {words bound}."
  return [{ when := "", requirements := [line] }]

private def namedPredicate (env : Environment) (book body : Expr) : Option Clauses := do
  let (test, truth) ← equality env body
  guard (truth.isConstOf ``Bool.true)
  let .app (.const predicate _) argument := test
    | none
  let some (.defnInfo _) := env.find? predicate
    | none
  let field ← fieldOf env book argument
  let subject := s!"The {words field} field must satisfy the predicate "
  let .str _ term := predicate
    | none
  return [{
    when := ""
    requirements := [s!"{subject}“{term}”."]
    meaning := some { term, declaration := predicate, preceding := subject }
  }]

def Recognize.invariant (env : Environment) (book body : Expr) : Option Clauses := do
  if let some requirement := fieldRequirement env book body none then
    return [{ when := "", requirements := [requirement.obligation] }]
  if let some reading := listBound env book body <|> namedPredicate env book body then
    return reading
  if let some (test, claim) := implication body then
    return ← conditional env book test claim none
  if let some (field, rows) := uniqueField env body then
    guard (rows == book)
    return [{ when := "", requirements := [s!"Each entry must have a unique {words field}."] }]
  let .forallE _ _ p _ := body
    | none
  let (mem, rest) ← implication p
  let a := mkBVar 0
  let col ← collection env book (← memberOf mem a)
  if let some requirement := fieldRequirement env a rest none then
    return [{
      when := s!"For each {words col.entity}"
      requirements := [requirement.obligation]
      meaning := some (eachEntity col.entity)
    }]
  if rest.isAppOf ``And then return ← relatedRecords env book col rest
  let (test, claim) ← implication rest
  conditional env a test claim (some col.entity)

def Recognize.preservedFields (env : Environment) (before after body : Expr) : Option String := do
  let .forallE _ type rest _ := body
    | none
  let (mem, existsMatch) ← implication rest
  guard ((← memberOf mem (mkBVar 0)) == before)
  let_expr Exists otherType pred := existsMatch
    | none
  guard (type == otherType)
  let .lam _ _ pair _ := pred
    | none
  let_expr And mem' fields := pair
    | none
  guard ((← memberOf mem' (mkBVar 0)) == after)
  return enumerate (← sharedFields env fields)

private def pluralField (label : String) : String :=
  if label.endsWith "y"
      && !(["ay", "ey", "iy", "oy", "uy"].any fun ending => label.endsWith ending) then
    (label.dropEnd 1).toString ++ "ies"
  else if ["s", "x", "z", "ch", "sh"].any (fun ending => label.endsWith ending) then
    label ++ "es"
  else
    label ++ "s"

private def calculation (env : Environment) (body : Expr) : Option String := do
  if body.isAppOf ``List.length then
    let_expr List.length _ rows := body
      | none
    let col ← collection env (mkBVar 0) rows
    return s!"The number of entries in the {words col.field} list."
  let_expr List.sum _ add zero values := body
    | none
  guard (add.isConstOf ``instAddNat)
  let_expr Zero.ofOfNat0 _ inst := zero
    | none
  guard (inst.isAppOf ``instOfNatNat)
  let (field, rows) ← mappedField env values
  let col ← collection env (mkBVar 0) rows
  guard (field.getPrefix == col.entity)
  let item := words col.entity
  let label := fieldLabel env field
  if words col.field == item ++ "s" && ! label.startsWith (item ++ " ") then
    return s!"The sum of all {item} {pluralField label}."
  return s!"The sum of the {label} values in the {words col.field} list."

def calculatedTerm (env : Environment) (name : Name) : Option Meaning := do
  guard (env.getProjectionFnInfo? name |>.isNone)
  let some (.defnInfo d) := env.find? name
    | none
  let .lam _ _ body _ := d.value
    | none
  let explanation := (calculation env body).filter fun s => (s.splitOn " ").length ≤ 25
  return { term := words name, declaration := name, preceding := "The ", explanation }

inductive Change where
  | unchanged
  | nonIncreasing
  | nonDecreasing

def Change.sentence (change : Change) (name : Name) : String :=
  let verb :=
    match change with
    | .unchanged => "stay the same"
    | .nonIncreasing => "not increase"
    | .nonDecreasing => "not decrease"
  s!"The {words name} must {verb}."

private def trueField (env : Environment) (base test : Expr) : Option Name := do
  let (field, value) ← equality env test
  guard (value.isConstOf ``Bool.true)
  fieldOf env base field

private partial def persistentFlags (env : Environment) (before after body : Expr)
    : Option Clauses := do
  if body.isAppOf ``And then
    let_expr And left right := body
      | none
    return (← persistentFlags env before after left) ++ (← persistentFlags env before after right)
  let (premise, conclusion) ← implication body
  let field ← trueField env before premise
  guard (trueField env after conclusion == some field)
  return [{
    when := s!"If the {words field} field was true"
    requirements := [s!"The {words field} field must stay true."]
  }]

def Recognize.transition (env : Environment) (before after body : Expr) : Option Clauses := do
  if let some reading := persistentFlags env before after body then return reading
  if let some fields := preservedFields env before after body then
    return [{
      when := "For each original entry"
      requirements := [s!"The new list must contain an entry with the same {fields}."]
    }]
  if let .forallE _ _ rest _ := body then
    if let some (mem, check) := implication rest then
      if memberOf mem (mkBVar 0) == some before && memberOf check (mkBVar 0) == some after then
        return [{
          when := ""
          requirements := ["Every entry in the original list must also occur in the new list."]
        }]
      if let some old := memberOf mem (mkBVar 0) then
        let field ← fieldOf env before old
        guard (memberOf check (mkBVar 0) == some (mkApp old.appFn! after))
        let label := words field
        return [{
          when := ""
          requirements :=
            [s!"Every entry in the original {label} list must also occur in the new {label} list."]
        }]
  let comparison (x y : Expr) (change : Change) : Option Clauses := do
    let .app (.const name _) base := x
      | none
    guard (base == after && y == mkApp x.appFn! before)
    let .forallE _ (.const type _) _ _ := (← env.find? name).type
      | none
    guard (name.getPrefix == type)
    return
      [{ when := "", requirements := [change.sentence name], meaning := calculatedTerm env name }]
  match_expr (meta := false) body with
  | Eq _ x y => comparison x y .unchanged
  | LE.le _ inst x y =>
    guard (inst.isConstOf ``instLENat)
    comparison x y .nonIncreasing <|> comparison y x .nonDecreasing
  | _ => none

end Reglur.Reading
