import Reglur.Reading.Expressions

/-! Recognise changes to a collection, including fields that the rule requires to stay the same. -/

namespace Reglur.Reading

open Lean Meta
open Recognize

private def recordFields (env : Environment) (entity : Name) (record : Expr)
    : Option (Array (Name × Expr)) := do
  let some (.ctorInfo ctor) := env.find? (← record.getAppFn.constName?)
    | none
  let fields := getStructureFields env entity
  guard (ctor.induct == entity && fields.size == record.getAppNumArgs)
  return fields.zip record.getAppArgs

-- Check every constructor argument. A second changed field makes this
-- pattern inapplicable, even when the first change looks familiar.
private def oneChange (env : Environment) (type : Name) (old new : Expr)
    : Option (Name × Expr) := do
  let mut changes := #[]
  for (field, value) in ← recordFields env type new do
    let projection := type ++ field
    unless fieldOf env old value == some projection do
      changes := changes.push (projection, value)
  let #[change] := changes
    | none
  return change

private partial def choices (env : Environment) (values : Expr) : Option (List Name) := do
  if values.isAppOf ``List.nil then return []
  let_expr List.cons _ head tail := values
    | none
  return (← enumName env head) :: (← choices env tail)

private partial def acceptedResponses (env : Environment) (response body : Expr)
    : Option (List Name) := do
  match_expr (meta := false) body with
  | Bool.or a b =>
    return (← acceptedResponses env response a) ++ (← acceptedResponses env response b)
  | BEq.beq _ inst lhs rhs =>
    guard (inst.isAppOf ``instBEqOfDecidableEq && lhs == response)
    return [← enumName env rhs]
  | List.contains _ inst values actual =>
    guard (inst.isAppOf ``instBEqOfDecidableEq && actual == response)
    let names ← choices env values
    guard (!names.isEmpty)
    return names
  | _ => none

private def meaningOf (env : Environment) (predicate : Name) (change : StateUpdate)
    : Option Meaning := do
  guard (env.getProjectionFnInfo? predicate |>.isNone)
  let some (.defnInfo d) := env.find? predicate
    | none
  let .lam _ _ body _ := d.value
    | none
  let response := mkApp (mkConst change.response) (mkBVar 0)
  let accepted := acceptedResponses env response body
  return {
    term := words predicate
    declaration := predicate
    preceding := "If the request is "
    responses := accepted.map (·.map fun name => s!"“{(words name).capitalize}”")
    update := some change
    accepted := accepted.getD []
  }

def Recognize.update (env : Environment) (request : Expr) (type : Name) (result : Expr)
    : Option Clauses := do
  let_expr ite _ condition _ changed before := result
    | none
  guard ((← beforeOf env request before) == type)
  let_expr Eq _ decision truth := condition
    | none
  guard (truth.isConstOf ``Bool.true)
  let .app (.const predicate _) arg := decision
    | none
  guard (arg == request && predicate.getString! == "accepted")
  let changed :=
    match changed with
    | .letE _ _ value body _ => body.instantiate1 value
    | other => other
  let (field, mapped) ← oneChange env type before changed
  let_expr List.map _ _ f rows := mapped
    | none
  let col ← collection env before rows
  guard (field == col.field)
  let .lam _ _ body _ := f
    | none
  let_expr ite _ test _ replacement original := body
    | none
  guard (original == mkBVar 0)
  let_expr Eq _ key requested := test
    | none
  guard (fieldOf env original key == some col.key)
  let identity ← fieldOf env request requested
  guard (identity.getString! == col.key.getString!)
  let (property, newValue) ← oneChange env col.entity original replacement
  let input ← fieldOf env request newValue
  guard (input.getString! == "target" || input.getString! == property.getString!)
  let item := words col.entity
  let list := words field
  let fields := (getStructureFields env col.entity).toList.map (col.entity ++ ·)
  let retained := (fields.filter (· != property)).map (fieldLabel env)
  let mut changes := [
    s!"Each {item} with the specified {fieldLabel env col.key} must have the requested \
      {words property}.",
    s!"These fields must stay the same for every {item}: {String.intercalate ", " retained}.",
    s!"All other {list} must stay the same.",
    s!"The number and order of {list} must stay the same."
  ]
  for other in getStructureFields env type do
    if type ++ other != field then
      changes := changes ++ [s!"The list of {words other} must stay the same."]
  let change := StateUpdate.mk (predicate.getPrefix ++ `response) field identity property input
  return [
    {
      when := "If the request is accepted"
      requirements := changes
      meaning := meaningOf env predicate change
    },
    { when := "Otherwise", requirements := [s!"The {words type} must stay the same."] }
  ]

private partial def selectedFields (env : Environment) (e : Expr) : Option (List Name) := do
  if e.isAppOfArity ``Prod.mk 4 then
    let_expr Prod.mk _ _ a b := e
      | none
    return (← selectedFields env a) ++ (← selectedFields env b)
  return [← fieldOf env (mkBVar 0) e]

partial def Recognize.unchanged (env : Environment) (request effect body : Expr)
    : Option (List String) := do
  if body.isAppOf ``And then
    let_expr And a b := body
      | none
    return (← unchanged env request effect a) ++ (← unchanged env request effect b)
  let_expr Eq _ lhs rhs := body
    | none
  let (left, right, fields) ←
    if lhs.isAppOf ``List.map then do
      let_expr List.map _ _ f rows := lhs
        | none
      let_expr List.map _ _ g old := rhs
        | none
      guard (f == g)
      let .lam _ _ tuple _ := f
        | none
      pure (rows, old, ← selectedFields env tuple)
    else
      pure (lhs, rhs, [])
  let .app _ after := left
    | none
  let_expr Reglur.Effect.after _ _ arg := after
    | none
  guard (arg == effect)
  let .app _ before := right
    | none
  let _ ← beforeOf env request before
  let col ← collection env before right
  guard (fieldOf env after left == some col.field)
  let list := words col.field
  if fields.isEmpty then return [s!"The list of {list} must stay the same."]
  if fields.contains col.key then
    let remaining := (fields.filter (· != col.key)).map (fieldLabel env)
    if (fieldLabel env col.key).endsWith " number" || col.key.getString! == "id" then
      let order := s!"The same {fieldLabel env col.key}s must appear in the same order."
      if remaining.isEmpty then return [order]
      return [order, s!"Each {words col.entity} must keep its {enumerate remaining}."]
    let order := s!"The same {list} must appear in the same order."
    let properties := enumerate (words col.key :: remaining)
    return [order, s!"Each {words col.entity} must keep its {properties}."]
  return [
    s!"The number of {list} must stay the same.",
    s!"At each position in the list, the {enumerate (fields.map (fieldLabel env))} must stay the \
      same."
  ]

private def adjustment (env : Environment) (request old new e : Expr) : Option (Name × String) := do
  let_expr Eq _ lhs rhs := e
    | none
  let (sum, total, smaller, larger, change) :=
    if lhs.isAppOf ``HAdd.hAdd then
      (lhs, rhs, new, old, "decrease")
    else
      (rhs, lhs, old, new, "increase")
  let_expr HAdd.hAdd _ _ _ inst field amount := sum
    | none
  let_expr instHAdd _ add := inst
    | none
  guard (add.isConstOf ``instAddNat)
  let property ← fieldOf env smaller field
  guard (fieldOf env larger total == some property)
  return (
    property,
    s!"the {words property} must {change} by the requested {← requestField env request amount}."
  )

private def updatedCollection (env : Environment) (effect result : Expr) (field : Name)
    : Option Unit := do
  let .app _ after := result
    | none
  let_expr Reglur.Effect.after _ _ owner := after
    | none
  guard (owner == effect && fieldOf env after result == some field)

private def pairedChanges (env : Environment) (request old new key cases : Expr) (id : String)
    : Option (List String) := do
  let_expr ite _ first _ debit more := cases
    | none
  let_expr ite _ second _ credit other := more
    | none
  let_expr Eq _ sourceKey source := first
    | none
  let_expr Eq _ destinationKey destination := second
    | none
  guard (sourceKey == key && destinationKey == key)
  let (field, debitLine) ← adjustment env request old new debit
  let (creditedField, creditLine) ← adjustment env request old new credit
  guard (field == creditedField)
  let_expr Eq _ current original := other
    | none
  guard (fieldOf env new current == some field && fieldOf env old original == some field)
  return [
    s!"If the {id} is the {← requestField env request source}, {debitLine}",
    s!"Otherwise, if the {id} is the {← requestField env request destination}, {creditLine}",
    s!"In all other cases, the {words field} must stay the same."
  ]

-- A bounded universal followed by a bounded existential. Preserve the direction:
-- this does not assert uniqueness or prohibit additional records afterwards.
def Recognize.paired (env : Environment) (request effect body : Expr) : Option (List String) := do
  let .forallE _ _ premise _ := body
    | none
  let (membership, conclusion) ← implication premise
  let rows ← memberOf membership (mkBVar 0)
  let .app _ before := rows
    | none
  let type ← beforeOf env request before
  let col ← collection env before rows
  let_expr Exists _ predicate := conclusion
    | none
  let .lam _ _ pair _ := predicate
    | none
  let_expr And newMembership constraints := pair
    | none
  let old := mkBVar 1
  let new := mkBVar 0
  updatedCollection env effect (← memberOf newMembership new) col.field
  let_expr And same cases := constraints
    | none
  let_expr Eq _ oldKey newKey := same
    | none
  guard (fieldOf env old oldKey == some col.key && fieldOf env new newKey == some col.key)
  let item := words col.entity
  let id := fieldLabel env col.key
  let book := words type
  let changes ← pairedChanges env request old new oldKey cases id
  return s!"For each {item} in the original {book}, the new {book} must contain a matching {item} \
      with the same {id}."
    :: changes

private def nextNumber (before value : Expr) : Option Unit := do
  let_expr HAdd.hAdd _ _ _ plus length one := value
    | none
  let_expr instHAdd _ add := plus
    | none
  let_expr List.length _ rows := length
    | none
  let_expr OfNat.ofNat _ n nat := one
    | none
  guard (add.isConstOf ``instAddNat && rows == before)
  guard (nat.isAppOf ``instOfNatNat && n.rawNatLit? == some 1)

-- Recognise an append-only history: one fresh, consecutively numbered row,
-- with every other field copied from the corresponding request input.
def Recognize.appendRecord (env : Environment) (request effect body : Expr)
    : Option (List String) := do
  let_expr Eq _ result history := body
    | none
  let_expr HAppend.hAppend _ _ _ inst before extra := history
    | none
  let_expr instHAppendOfAppend _ append := inst
    | none
  guard (append.isAppOf ``List.instAppend)
  let .app _ book := before
    | none
  let _ ← beforeOf env request book
  let col ← collection env book before
  updatedCollection env effect result col.field
  let_expr List.cons _ record tail := extra
    | none
  guard (tail.isAppOf ``List.nil)
  let mut inputs := []
  for (field, value) in ← recordFields env col.entity record do
    if col.entity ++ field == col.key then
      nextNumber before value
    else
      let input ← requestField env request value
      guard (input == words field)
      inputs := inputs ++ [input]
  guard (!inputs.isEmpty)
  let item := words col.entity
  let list := words col.field
  return [
    s!"The list of {list} must keep all previous entries in their original order.",
    s!"Exactly one new {item} must appear at the end of the list.",
    s!"The {fieldLabel env col.key} must be one more than the previous number of {list}.",
    s!"The {enumerate inputs} must match the request."
  ]

def Recognize.prependRecord (env : Environment) (request effect body : Expr) : Option Clauses := do
  let_expr Eq _ result history := body
    | none
  let_expr List.cons _ record rows := history
    | none
  let .app _ before := rows
    | none
  guard ((← requestProjection env request before).getString! == "before")
  let col ← collection env before rows
  updatedCollection env effect result col.field
  let item := words col.entity
  let mut copied := []
  let mut returned := []
  for (field, value) in ← recordFields env col.entity record do
    if value.isAppOf ``Reglur.Effect.returned then
      let_expr Reglur.Effect.returned _ _ owner := value
        | none
      guard (owner == effect)
      let label := if field.getString! == "response" then "" else s!" in the {words field} field"
      returned := returned ++ [s!"The new {item} must record the response to this request{label}."]
    else
      guard ((← requestProjection env request value).getString! == field.getString!)
      copied := copied ++ [words field]
  guard (!copied.isEmpty)
  let list := words col.field
  let lines :=
    [
      s!"The list of {list} must start with exactly one new {item}.",
      s!"The {enumerate copied} must match the request."
    ] ++ returned
      ++ [s!"The rest of the list must match the previous list of {list}, in the same order."]
  return [{ when := "", requirements := lines }]

private partial def matchingInputs (env : Environment) (request original test : Expr)
    : Option (List String) := do
  if test.isAppOf ``And then
    let_expr And a b := test
      | none
    return (← matchingInputs env request original a) ++ (← matchingInputs env request original b)
  let_expr Eq _ a b := test
    | none
  let field ← requestProjection env request a
  guard (field.getString! == (← fieldOf env original b).getString!)
  return [words field]

def Recognize.unchangedDecision (env : Environment) (request effect body : Expr)
    : Option Clauses := do
  let_expr And preservation decision := body
    | none
  let_expr Eq _ after before := preservation
    | none
  let_expr Reglur.Effect.after type _ owner := after
    | none
  guard (owner == effect && (← requestProjection env request before).getString! == "before")
  let_expr Eq _ actual expected := decision
    | none
  let_expr Reglur.Effect.returned _ _ arg := actual
    | none
  guard (arg == effect)
  let_expr ite _ test _ yes no := expected
    | none
  let .app _ original := yes
    | none
  let source ← fieldOf env request original
  let response ← fieldOf env original yes
  guard (response.getString! == "response")
  let fields ← matchingInputs env request original test
  let record := s!"the {words source} {words response.getPrefix}"
  let verb := if fields.length == 1 then "matches" else "match"
  let rows := [
    Decision.mk s!"The {enumerate fields} {verb} {record}" s!"The {words response} from {record}"
      none,
    Decision.mk "Otherwise" (← enumValue env no) none
  ]
  return [{
    when := ""
    requirements := [s!"The {words (← type.constName?)} must stay the same in both cases."]
    decisions := rows
  }]

end Reglur.Reading
