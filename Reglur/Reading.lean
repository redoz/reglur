import Reglur.Domain
import Reglur.Rules
import Reglur.Outcome
import Reglur.Reading.Model

/-!
Controlled English for the reading edition. Recognise whole expressions, not
fragments of pretty-printed text. An unsupported obligation cancels the reading.
-/
namespace Reglur.Reading

open Lean Meta

private def answerNode (response : String) := Json.mkObj [("response", response)]

private def questionNode (question : String) (negative : Bool) (answer next : Json) :=
  Json.mkObj [("guard", question), ("yes", if negative then next else answer),
    ("no", if negative then answer else next), ("exit", if negative then "no" else "yes")]

def activity (rows : List Decision) : Json :=
  rows.foldr (fun row next =>
    let answer := answerNode row.response
    if row.condition == "Otherwise" then answer
    else questionNode row.condition false answer next) Json.null

/-- Use the same key terminology in requirements, entity diagrams and action inputs. -/
def fieldLabel (env : Environment) (field : Name) : String := Id.run do
  let label := words field
  let some (.entity key) := Domain.lookup env field.getPrefix | return label
  if field != key then return label
  match label with
  | "number" => return words field.getPrefix ++ " number"
  | "id" => return words field.getPrefix ++ " ID"
  | _ => return label

private def fieldOf (env : Environment) (base e : Expr) : Option Name := do
  let .app (.const field _) obj := e | none
  guard (obj == base && (env.getProjectionFnInfo? field).isSome)
  return field

private def enumName (env : Environment) (e : Expr) : Option Name := do
  let .const name _ := e | none
  let some (.ctorInfo _) := env.find? name | none
  return name

private def enumValue (env : Environment) (e : Expr) : Option String := do
  return "“" ++ (words (← enumName env e)).capitalize ++ "”"

private def collection (env : Environment) (base e : Expr) : Option Domain.Collection := do
  let field ← fieldOf env base e
  let .domain fields ← Domain.lookup env field.getPrefix | none
  fields.find? (·.field == field)

private def beforeOf (env : Environment) (request e : Expr) : Option Name := do
  let field ← fieldOf env request e
  guard (field.getString! == "before")
  let .forallE _ _ (.const type _) _ := (← env.find? field).type | none
  return type

-- Check every constructor argument. A second changed field makes this
-- pattern inapplicable, even when the first change looks familiar.
private def oneChange (env : Environment) (type : Name) (old new : Expr) :
    Option (Name × Expr) := do
  let some (.ctorInfo ctor) := env.find? (← new.getAppFn.constName?) | none
  let fields := getStructureFields env type
  guard (ctor.induct == type && fields.size == new.getAppNumArgs)
  let mut changes := #[]
  for field in fields, arg in new.getAppArgs do
    let proj := type ++ field
    unless fieldOf env old arg == some proj do changes := changes.push (proj, arg)
  let #[(field, value)] := changes | none
  return (field, value)

private partial def choices (env : Environment) (values : Expr) : Option (List Name) := do
  if values.isAppOf ``List.nil then return []
  let_expr List.cons _ head tail := values | none
  return (← enumName env head) :: (← choices env tail)

private partial def acceptedResponses (env : Environment) (response body : Expr) :
    Option (List Name) := do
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

private def meaningOf (env : Environment) (predicate : Name) (change : StateUpdate) : Option Meaning := do
  guard (env.getProjectionFnInfo? predicate |>.isNone)
  let some (.defnInfo d) := env.find? predicate | none
  let .lam _ _ body _ := d.value | none
  let response := mkApp (mkConst change.response) (mkBVar 0)
  let accepted := acceptedResponses env response body
  return { term := words predicate, declaration := predicate, preceding := "If the request is ",
           responses := accepted.map (·.map fun n => "“" ++ (words n).capitalize ++ "”")
           update := some change, accepted := accepted.getD [] }

private def eachEntity (entity : Name) : Meaning :=
  { term := words entity, declaration := entity, preceding := "For each " }

private def update (env : Environment) (request : Expr) (type : Name) (result : Expr) :
    Option Clauses := do
  let_expr ite _ condition _ changed before := result | none
  guard ((← beforeOf env request before) == type)
  let_expr Eq _ decision truth := condition | none
  guard (truth.isConstOf ``Bool.true)
  let .app (.const predicate _) arg := decision | none
  guard (arg == request && predicate.getString! == "accepted")
  let changed := match changed with
    | .letE _ _ value body _ => body.instantiate1 value
    | other => other
  let (field, mapped) ← oneChange env type before changed
  let_expr List.map _ _ f rows := mapped | none
  let col ← collection env before rows
  guard (field == col.field)
  let .lam _ _ body _ := f | none
  let_expr ite _ test _ replacement original := body | none
  guard (original == mkBVar 0)
  let_expr Eq _ key requested := test | none
  guard (fieldOf env original key == some col.key)
  let identity ← fieldOf env request requested
  guard (identity.getString! == col.key.getString!)
  let (property, newValue) ← oneChange env col.entity original replacement
  let input ← fieldOf env request newValue
  guard (input.getString! == "target" || input.getString! == property.getString!)
  let item := words col.entity
  let list := words field
  let retained := (getStructureFields env col.entity).filter fun f => col.entity ++ f != property
  let mut changes := [
    s!"Each {item} with the specified {fieldLabel env col.key} must have the requested {words property}.",
    s!"These fields must stay the same for every {item}: {String.intercalate ", " (retained.toList.map fun f => fieldLabel env (col.entity ++ f))}.",
    s!"All other {list} must stay the same.",
    s!"The number and order of {list} must stay the same."]
  for other in getStructureFields env type do
    if type ++ other != field then
      changes := changes ++ [s!"The list of {words other} must stay the same."]
  let change := StateUpdate.mk (predicate.getPrefix ++ `response) field identity property input
  return [{ when := "If the request is accepted", requirements := changes, meaning := meaningOf env predicate change },
          { when := "Otherwise", requirements := [s!"The {words type} must stay the same."] }]

private def memberOf (test item : Expr) : Option Expr := do
  let_expr Membership.mem _ _ inst rows x := test | none
  guard (x == item && inst.isAppOf ``List.instMembership)
  return rows

private def implication (e : Expr) : Option (Expr × Expr) := do
  let .forallE _ premise body _ := e | none
  guard (!body.hasLooseBVar 0)
  return (premise, body.lowerLooseBVars 1 1)

private def enumerate (labels : List String) : String :=
  match labels.reverse with
  | [] => ""
  | [only] => only
  | last :: rest => String.intercalate ", " rest.reverse ++ " and " ++ last

-- Under both inner binders, #0 is the related record and #1 the outer record.
private def sharedField (env : Environment) (claim : Expr) : Option String := do
  let_expr Eq _ lhs rhs := claim | none
  let left ← fieldOf env (mkBVar 0) lhs
  let right ← fieldOf env (mkBVar 1) rhs
  guard (left.getString! == right.getString!)
  return words left

private partial def sharedFields (env : Environment) (claim : Expr) : Option (List String) := do
  if claim.isAppOf ``And then
    let_expr And first rest := claim | none
    return (← sharedFields env first) ++ (← sharedFields env rest)
  return [← sharedField env claim]

-- An equivalence determines existence, not uniqueness. The universal clause
-- must cover the very same collection and relationship as the existential.
private def relatedRecords (env : Environment) (book : Expr) (outer : Domain.Collection)
    (body : Expr) : Option Clauses := do
  let_expr And existence agreement := body | none
  let_expr Iff test witness := existence | none
  let_expr Eq _ property value := test | none
  let condition := words (← fieldOf env (mkBVar 0) property)
  let label ← enumValue env value
  let_expr Exists _ predicate := witness | none
  let .lam _ _ pair _ := predicate | none
  let_expr And membership link := pair | none
  let inner ← collection env book (← memberOf membership (mkBVar 0))
  let .app (.app (.const relation _) source) target := link | none
  guard (source == mkBVar 0 && target == mkBVar 1)
  let some (.relationship fromType toType _ _) := Domain.lookup env relation | none
  guard (fromType == inner.entity && toType == outer.entity)
  let some (.defnInfo info) := env.find? relation | none
  let .lam _ _ (.lam _ _ definition _) _ := info.value | none
  let key ← sharedField env (definition.instantiateRev #[source, target])
  let .forallE _ _ rest _ := agreement | none
  let (rows, rest) ← implication rest
  let (matchTest, fields) ← implication rest
  guard (rows == membership && matchTest == link)
  let names := enumerate (← sharedFields env fields)
  let item := words outer.entity
  let other := words inner.entity
  return [{ when := s!"For each {item}", requirements := [
    s!"If the {condition} is {label}, at least one {other} must have the same {key} as the {item}.",
    s!"For any other {condition}, there must be no {other} with that {key}.",
    s!"Every {other} with that {key} must match the {item}’s {names}."], meaning := some (eachEntity outer.entity) }]

private def mappedField (env : Environment) (e : Expr) : Option (Name × Expr) := do
  let_expr List.map _ _ projection rows := e | none
  let .lam _ _ body _ := projection | none
  return (← fieldOf env (mkBVar 0) body, rows)

private def uniqueField (env : Environment) (body : Expr) : Option (Name × Expr) := do
  let_expr List.Nodup _ values := body | none
  mappedField env values

/-- The slots in a conditional requirement. The editor fills these
from the snapshot; the reader recovers them from the checked expression. -/
structure EntityRequirement where
  entity : String := "{entity}"
  property : String := "{property}"
  value : String := "{value}"
  field : String := "{field}"
  expected : String := "{number}"
  prohibited : Bool := false

def EntityRequirement.condition (r : EntityRequirement) : String :=
  if r.entity.isEmpty then s!"If the {r.property} is {r.value}"
  else s!"For each {r.entity} with {r.property} {r.value}"

def EntityRequirement.obligation (r : EntityRequirement) (pending := false) : String :=
  let action := if pending then "{obligation}" else
    (if r.prohibited then "not be " else "be ") ++ r.expected
  s!"The {r.field} must {action}."

def EntityRequirement.sentence (r : EntityRequirement) (pending := false) : String :=
  r.condition ++ ", " ++ (r.obligation pending).decapitalize

private def conditional (env : Environment) (item test claim : Expr) (entity : Option Name)
    (response : Option Expr := none) :
    Option Clauses := do
  let_expr Eq _ property value := test | none
  let (field, amount, prohibited) ← match_expr (meta := false) claim with
    | Eq _ field amount => some (field, amount, false)
    | Ne _ field amount => some (field, amount, true)
    | _ => none
  let (label, expected) ← if let some answer := response then
      guard (field == answer)
      pure ("response", ← enumValue env amount)
    else do
      let label := words (← fieldOf env item field)
      if let some other := fieldOf env item amount then
        pure (label, s!"the {words other}")
      else
        let_expr OfNat.ofNat _ n inst := amount | none
        guard (inst.isAppOf ``instOfNatNat)
        pure (label, toString (← n.rawNatLit?))
  let r : EntityRequirement := {
    entity := entity.map words |>.getD "", property := words (← fieldOf env item property)
    value := ← enumValue env value, field := label
    expected, prohibited }
  let outcome := if response.isSome && !prohibited then
      some (ResponseCondition.mk [s!"The {r.property} is {r.value}"] false expected)
    else none
  return [{ when := r.condition, requirements := [r.obligation], meaning := entity.map eachEntity, outcome }]

private def invariant (env : Environment) (book body : Expr) : Option Clauses := do
  if let some (test, claim) := implication body then
    return ← conditional env book test claim none
  if let some (field, rows) := uniqueField env body then
    guard (rows == book)
    return [{ when := "", requirements := [s!"Each entry must have a unique {words field}."] }]
  let .forallE _ _ p _ := body | none
  let (mem, rest) ← implication p
  let a := mkBVar 0
  let col ← collection env book (← memberOf mem a)
  if rest.isAppOf ``And then return ← relatedRecords env book col rest
  let (test, claim) ← implication rest
  conditional env a test claim (some col.entity)

private def preservedFields (env : Environment) (before after body : Expr) : Option String := do
  let .forallE _ type rest _ := body | none
  let (mem, existsMatch) ← implication rest
  guard ((← memberOf mem (mkBVar 0)) == before)
  let_expr Exists otherType pred := existsMatch | none
  guard (type == otherType)
  let .lam _ _ pair _ := pred | none
  let_expr And mem' fields := pair | none
  guard ((← memberOf mem' (mkBVar 0)) == after)
  return enumerate (← sharedFields env fields)

private def pluralField (label : String) : String :=
  if label.endsWith "y" && !(["ay", "ey", "iy", "oy", "uy"].any fun ending => label.endsWith ending) then
    (label.dropEnd 1).toString ++ "ies"
  else if ["s", "x", "z", "ch", "sh"].any (fun ending => label.endsWith ending) then label ++ "es"
  else label ++ "s"

private def calculation (env : Environment) (body : Expr) : Option String := do
  if body.isAppOf ``List.length then
    let_expr List.length _ rows := body | none
    let col ← collection env (mkBVar 0) rows
    return s!"The number of entries in the {words col.field} list."
  let_expr List.sum _ add zero values := body | none
  guard (add.isConstOf ``instAddNat)
  let_expr Zero.ofOfNat0 _ inst := zero | none
  guard (inst.isAppOf ``instOfNatNat)
  let (field, rows) ← mappedField env values
  let col ← collection env (mkBVar 0) rows
  guard (field.getPrefix == col.entity)
  let item := words col.entity
  let label := fieldLabel env field
  if words col.field == item ++ "s" && !label.startsWith (item ++ " ") then
    return s!"The sum of all {item} {pluralField label}."
  return s!"The sum of the {label} values in the {words col.field} list."

def calculatedTerm (env : Environment) (name : Name) : Option Meaning := do
  guard (env.getProjectionFnInfo? name |>.isNone)
  let some (.defnInfo d) := env.find? name | none
  let .lam _ _ body _ := d.value | none
  let explanation := (calculation env body).filter fun s => (s.splitOn " ").length ≤ 25
  return { term := words name, declaration := name, preceding := "The ", explanation }

inductive Change where
  | unchanged | nonIncreasing | nonDecreasing

def Change.sentence (change : Change) (name : Name) : String :=
  let verb := match change with
    | .unchanged => "stay the same"
    | .nonIncreasing => "not increase"
    | .nonDecreasing => "not decrease"
  s!"The {words name} must {verb}."

private def transition (env : Environment) (before after body : Expr) : Option Clauses := do
  if let some fields := preservedFields env before after body then
    return [{ when := "For each original entry",
              requirements := [s!"The new list must contain an entry with the same {fields}."] }]
  if let .forallE _ _ rest _ := body then
    if let some (mem, check) := implication rest then
      if memberOf mem (mkBVar 0) == some before && memberOf check (mkBVar 0) == some after then
        return [{ when := "", requirements := ["Every entry in the original list must also occur in the new list."] }]
      if let some old := memberOf mem (mkBVar 0) then
        let field ← fieldOf env before old
        guard (memberOf check (mkBVar 0) == some (mkApp old.appFn! after))
        let label := words field
        return [{ when := "", requirements := [s!"Every entry in the original {label} list must also occur in the new {label} list."] }]
  let comparison (x y : Expr) (change : Change) : Option Clauses := do
    let .app (.const name _) base := x | none
    guard (base == after && y == mkApp x.appFn! before)
    let .forallE _ (.const type _) _ _ := (← env.find? name).type | none
    guard (name.getPrefix == type)
    return [{ when := "", requirements := [change.sentence name],
              meaning := calculatedTerm env name }]
  match_expr (meta := false) body with
  | Eq _ x y => comparison x y .unchanged
  | LE.le _ inst x y =>
    guard (inst.isConstOf ``instLENat)
    comparison x y .nonIncreasing <|> comparison y x .nonDecreasing
  | _ => none

private partial def selectedFields (env : Environment) (e : Expr) : Option (List Name) := do
  if e.isAppOfArity ``Prod.mk 4 then
    let_expr Prod.mk _ _ a b := e | none
    return (← selectedFields env a) ++ (← selectedFields env b)
  return [← fieldOf env (mkBVar 0) e]

private partial def unchanged (env : Environment) (request effect body : Expr) :
    Option (List String) := do
  if body.isAppOf ``And then
    let_expr And a b := body | none
    return (← unchanged env request effect a) ++ (← unchanged env request effect b)
  let_expr Eq _ lhs rhs := body | none
  let (left, right, fields) ← if lhs.isAppOf ``List.map then do
      let_expr List.map _ _ f rows := lhs | none
      let_expr List.map _ _ g old := rhs | none
      guard (f == g)
      let .lam _ _ tuple _ := f | none
      pure (rows, old, ← selectedFields env tuple)
    else pure (lhs, rhs, [])
  let .app _ after := left | none
  let_expr Reglur.Effect.after _ _ arg := after | none
  guard (arg == effect)
  let .app _ before := right | none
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
  return [s!"The number of {list} must stay the same.",
          s!"At each position in the list, the {enumerate (fields.map (fieldLabel env))} must stay the same."]

-- Follow only Lean's actual parent projections, including indirect parents.
private partial def requestProjection (env : Environment) (request e : Expr) : Option Name := do
  let .app _ obj := e | none
  if obj != request then
    let parent ← requestProjection env request obj
    let _ ← isSubobjectField? env parent.getPrefix (.mkSimple parent.getString!)
  fieldOf env obj e

private def requestField (env : Environment) (request e : Expr) : Option String :=
  (requestProjection env request e).map words

private def adjustment (env : Environment) (request old new e : Expr) : Option (Name × String) := do
  let_expr Eq _ lhs rhs := e | none
  let debit := lhs.isAppOf ``HAdd.hAdd
  let_expr HAdd.hAdd _ _ _ inst field amount := (if debit then lhs else rhs) | none
  let_expr instHAdd _ add := inst | none
  guard (add.isConstOf ``instAddNat)
  let property ← fieldOf env (if debit then new else old) field
  guard (fieldOf env (if debit then old else new) (if debit then rhs else lhs) == some property)
  let change := if debit then "decrease" else "increase"
  return (property, s!"the {words property} must {change} by the requested {← requestField env request amount}.")

-- A bounded universal followed by a bounded existential. Preserve the direction:
-- this does not assert uniqueness or prohibit additional records afterwards.
private def paired (env : Environment) (request effect body : Expr) : Option (List String) := do
  let .forallE _ _ p _ := body | none
  let (mem, rest) ← implication p
  let rows ← memberOf mem (mkBVar 0)
  let .app _ before := rows | none
  let type ← beforeOf env request before
  let col ← collection env before rows
  let_expr Exists _ pred := rest | none
  let .lam _ _ pair _ := pred | none
  let_expr And mem' constraints := pair | none
  let old := mkBVar 1
  let new := mkBVar 0
  let afterRows ← memberOf mem' new
  let .app _ after := afterRows | none
  let_expr Reglur.Effect.after _ _ arg := after | none
  guard (arg == effect && fieldOf env after afterRows == some col.field)
  let_expr And same cases := constraints | none
  let_expr Eq _ key key' := same | none
  guard (fieldOf env old key == some col.key && fieldOf env new key' == some col.key)
  let_expr ite _ first _ debit more := cases | none
  let_expr ite _ second _ credit other := more | none
  let_expr Eq _ a source := first | none
  let_expr Eq _ b destination := second | none
  guard (a == key && b == key)
  let (field, line) ← adjustment env request old new debit
  let (field', line') ← adjustment env request old new credit
  let_expr Eq _ x y := other | none
  guard (field == field' && fieldOf env new x == some field && fieldOf env old y == some field)
  let item := words col.entity
  let id := fieldLabel env col.key
  let book := words type
  return [s!"For each {item} in the original {book}, the new {book} must contain a matching {item} with the same {id}.",
    s!"If the {id} is the {← requestField env request source}, {line}",
    s!"Otherwise, if the {id} is the {← requestField env request destination}, {line'}",
    s!"In all other cases, the {words field} must stay the same."]

-- Recognise an append-only history: one fresh, consecutively numbered row,
-- with every other field copied from the corresponding request input.
private def appendRecord (env : Environment) (request effect body : Expr) : Option (List String) := do
  let_expr Eq _ result history := body | none
  let_expr HAppend.hAppend _ _ _ inst before extra := history | none
  let_expr instHAppendOfAppend _ append := inst | none
  guard (append.isAppOf ``List.instAppend)
  let .app _ book := before | none
  let _ ← beforeOf env request book
  let col ← collection env book before
  let .app _ next := result | none
  let_expr Reglur.Effect.after _ _ arg := next | none
  guard (arg == effect && fieldOf env next result == some col.field)
  let_expr List.cons _ record tail := extra | none
  guard (tail.isAppOf ``List.nil)
  let some (.ctorInfo ctor) := env.find? (← record.getAppFn.constName?) | none
  let fields := getStructureFields env col.entity
  guard (ctor.induct == col.entity && fields.size == record.getAppNumArgs)
  let mut inputs := []
  for field in fields, value in record.getAppArgs do
    if col.entity ++ field == col.key then
      let_expr HAdd.hAdd _ _ _ plus length one := value | none
      let_expr instHAdd _ add := plus | none
      let_expr List.length _ rows := length | none
      let_expr OfNat.ofNat _ n nat := one | none
      guard (add.isConstOf ``instAddNat && rows == before && nat.isAppOf ``instOfNatNat && n.rawNatLit? == some 1)
    else
      let input ← requestField env request value
      guard (input == words field)
      inputs := inputs ++ [input]
  guard (!inputs.isEmpty)
  let item := words col.entity
  let list := words col.field
  return [s!"The list of {list} must keep all previous entries in their original order.",
    s!"Exactly one new {item} must appear at the end of the list.",
    s!"The {fieldLabel env col.key} must be one more than the previous number of {list}.",
    s!"The {enumerate inputs} must match the request."]

private def prependRecord (env : Environment) (request effect body : Expr) : Option Clauses := do
  let_expr Eq _ result history := body | none
  let_expr List.cons _ record rows := history | none
  let .app _ before := rows | none
  guard ((← requestProjection env request before).getString! == "before")
  let col ← collection env before rows
  let .app _ after := result | none
  let_expr Reglur.Effect.after _ _ arg := after | none
  guard (arg == effect && fieldOf env after result == some col.field)
  let some (.ctorInfo ctor) := env.find? (← record.getAppFn.constName?) | none
  let fields := getStructureFields env col.entity
  guard (ctor.induct == col.entity && fields.size == record.getAppNumArgs)
  let item := words col.entity
  let mut copied := []
  let mut returned := []
  for field in fields, value in record.getAppArgs do
    if value.isAppOf ``Reglur.Effect.returned then
      let_expr Reglur.Effect.returned _ _ owner := value | none
      guard (owner == effect)
      let label := if field.getString! == "response" then "" else s!" in the {words field} field"
      returned := returned ++ [s!"The new {item} must record the response to this request{label}."]
    else
      guard ((← requestProjection env request value).getString! == field.getString!)
      copied := copied ++ [words field]
  guard (!copied.isEmpty)
  let list := words col.field
  let lines := [s!"The list of {list} must start with exactly one new {item}.",
    s!"The {enumerate copied} must match the request."] ++ returned ++
    [s!"The rest of the list must match the previous list of {list}, in the same order."]
  return [{ when := "", requirements := lines }]

private partial def matchingInputs (env : Environment) (request original test : Expr) :
    Option (List String) := do
  if test.isAppOf ``And then
    let_expr And a b := test | none
    return (← matchingInputs env request original a) ++ (← matchingInputs env request original b)
  let_expr Eq _ a b := test | none
  let field ← requestProjection env request a
  guard (field.getString! == (← fieldOf env original b).getString!)
  return [words field]

private def unchangedDecision (env : Environment) (request effect body : Expr) : Option Clauses := do
  let_expr And preservation decision := body | none
  let_expr Eq _ after before := preservation | none
  let_expr Reglur.Effect.after type _ owner := after | none
  guard (owner == effect && (← requestProjection env request before).getString! == "before")
  let_expr Eq _ actual expected := decision | none
  let_expr Reglur.Effect.returned _ _ arg := actual | none
  guard (arg == effect)
  let_expr ite _ test _ yes no := expected | none
  let .app _ original := yes | none
  let source ← fieldOf env request original
  let response ← fieldOf env original yes
  guard (response.getString! == "response")
  let fields ← matchingInputs env request original test
  let record := s!"the {words source} {words response.getPrefix}"
  let verb := if fields.length == 1 then "matches" else "match"
  let rows := [Decision.mk s!"The {enumerate fields} {verb} {record}" s!"The {words response} from {record}" none,
               Decision.mk "Otherwise" (← enumValue env no) none]
  return [{ when := "", requirements := [s!"The {words (← type.constName?)} must stay the same in both cases."], decisions := rows }]

-- Stateless decisions on a list of choices. Preserve both positive and
-- negative membership tests; a missing choice is not an empty list.
private def choiceCondition (env : Environment) (request test : Expr) : Option String := do
  if test.isAppOf ``Eq then
    let_expr Eq _ field empty := test | none
    guard (empty.isAppOf ``List.nil)
    return s!"the list of {words (← fieldOf env request field)} is empty"
  let_expr And first second := test | none
  let_expr Membership.mem _ _ _ _ a := first | none
  let rows ← memberOf first a
  let field ← fieldOf env request rows
  let negative := second.isAppOf ``Not
  let check := if negative then second.appArg! else second
  let_expr Membership.mem _ _ _ _ b := check | none
  guard ((← memberOf check b) == rows)
  let join := if negative then "but not" else "and"
  return s!"the list of {words field} includes {← enumValue env a} {join} {← enumValue env b}"

-- A field may have a bound with an optional upper limit. Check the actual
-- comparison and the default for an absent limit before describing it.
private def optionalLimit (env : Environment) (row test : Expr) : Option String := do
  let .app (.const predicate _) bound := test | none
  let field ← fieldOf env row bound
  let some (.defnInfo info) := env.find? predicate | none
  let .lam _ _ body _ := info.value | none
  let_expr LE.le _ inst lower limit := body | none
  guard (inst.isConstOf ``instLENat)
  let_expr Option.getD _ upper fallback := limit | none
  guard (fallback == lower)
  let lo := words (← fieldOf env (mkBVar 0) lower)
  let hi := words (← fieldOf env (mkBVar 0) upper)
  return s!"if the {hi} {words field} exists, the {lo} {words field} must not exceed it."

private partial def rowConditions (env : Environment) (book body : Expr) : Option (List String) := do
  if body.isAppOf ``And then
    let_expr And a b := body | none
    return (← rowConditions env book a) ++ (← rowConditions env book b)
  let row := mkBVar 0
  if let some line := optionalLimit env row body then return [line]
  let_expr Membership.mem _ _ _ _ value := body | none
  let rows ← memberOf body value
  let name := words (← fieldOf env row value)
  if let some field := fieldOf env row rows then
    return [s!"the {name} must be one of its {words field}."]
  let (field, records) ← mappedField env rows
  let col ← collection env book records
  return [s!"the {name} must match a {words field} in the list of {words col.field}."]

private partial def domainConditions (env : Environment) (book body : Expr) : Option (List ConditionGroup) := do
  if let .letE _ _ value rest _ := body then
    return ← domainConditions env book (rest.instantiate1 value)
  if body.isAppOf ``And then
    let_expr And a b := body | none
    return (← domainConditions env book a) ++ (← domainConditions env book b)
  if let some (field, rows) := uniqueField env body then
    let col ← collection env book rows
    return [⟨"", [s!"Each {words col.entity} must have a unique {words field}."]⟩]
  let .forallE _ _ rest _ := body | none
  let (mem, conditions) ← implication rest
  let col ← collection env book (← memberOf mem (mkBVar 0))
  let lines ← rowConditions env book conditions
  let heading := s!"For each {words col.entity}"
  if let [line] := lines then return [⟨"", [s!"{heading}, {line}"]⟩]
  return [⟨heading, lines.map String.capitalize⟩]

private def domainClause (groups : List ConditionGroup) (fails : Bool) (label : String) : Clause :=
  let lines := groups.flatMap (·.lines)
  let heading := if !fails then "If all these conditions hold"
    else if lines.length == 1 then "If this condition fails" else "If any of these conditions fails"
  let hasHeading := groups.any (!·.heading.isEmpty)
  let plain := if hasHeading then [] else lines
  { when := s!"{heading}, the response must be {label}", requirements := plain
    groups := if hasHeading then groups else []
    outcome := some ⟨plain, fails, label⟩ }

private def numericCondition (env : Environment) (request test : Expr) : Option String := do
  let (field, relation, value) ← match_expr (meta := false) test with
    | Eq _ a b => some (a, "is", b)
    | Ne _ a b => some (a, "differs from", b)
    | LT.lt _ inst a b => do
      guard (inst.isConstOf ``instLTNat)
      pure (a, "is less than", b)
    | LE.le _ inst a b => do
      guard (inst.isConstOf ``instLENat)
      pure (b, "is at least", a)
    | _ => none
  let_expr OfNat.ofNat _ n inst := value | none
  guard (inst.isAppOf ``instOfNatNat)
  return s!"the {words (← fieldOf env request field)} {relation} {← n.rawNatLit?}"

private def stateless (env : Environment) (request response body : Expr) : Option Clauses := do
  let (test, claim) ← implication body
  if let some clauses := conditional env request test claim none (some response) then
    return clauses
  if test.isAppOf ``Ne && test.getAppArgs[1]? == some response then
    let_expr Ne _ _ value := test | none
    return [domainClause (← domainConditions env request claim) true (← enumValue env value)]
  let_expr Eq _ answer value := claim | none
  guard (answer == response)
  let label ← enumValue env value
  if let some condition := choiceCondition env request test <|> numericCondition env request test then
    return [{ when := s!"If {condition}", requirements := [s!"The response must be {label}."],
              outcome := some ⟨[condition.capitalize], false, label⟩ }]
  let .app (.const predicate _) arg := test | none
  guard (arg == request)
  let some (.defnInfo info) := env.find? predicate | none
  let .lam _ _ conditions _ := info.value | none
  return [domainClause (← domainConditions env request (conditions.instantiate1 request)) false label]

-- Recognise the two directions of a list inclusion separately. A list
-- computed from the request keeps its name, just like an ordinary field.
private def listInclusion (env : Environment) (request answer body : Expr) : Option Clauses := do
  let listName := fun (rows : Expr) => do
    let .app (.const name _) arg := rows | none
    guard (arg == request)
    let title := words name
    return if title.startsWith "in " then title else s!"in the list of {title}"
  if let .app (.app (.const predicate _) rows) result := body then
    guard (result == answer)
    let some (.defnInfo info) := env.find? predicate | none
    let fields ← preservedFields env rows answer (mkApp2 info.value rows answer).headBeta
    return [{ when := s!"For each entry {← listName rows}",
              requirements := [s!"The result must contain an entry with the same {fields}."] }]
  let .forallE _ _ rest _ := body | none
  let (mem, check) ← implication rest
  guard ((← memberOf mem (mkBVar 0)) == answer)
  let_expr Membership.mem _ _ _ _ value := check | none
  let (field, rows) ← mappedField env (← memberOf check value)
  guard (fieldOf env (mkBVar 0) value == some field)
  return [{ when := "For each entry in the result",
            requirements := [s!"There must be an entry {← listName rows} with the same {words field}."] }]

private def rule (env : Environment) (request effect body : Expr) : Option Clauses := do
  if let some reading := stateless env request effect body then return reading
  if let some reading := listInclusion env request effect body then return reading
  if let some reading := prependRecord env request effect body then return reading
  if let some reading := unchangedDecision env request effect body then return reading
  if let some lines := unchanged env request effect body then return [{ when := "", requirements := lines }]
  if body.isAppOf ``Eq then
    let_expr Eq _ lhs rhs := body | none
    let_expr Reglur.Effect.after type _ arg := lhs | none
    guard (arg == effect)
    let .app (.const name []) input := rhs | none
    guard (input == request)
    let some (.defnInfo helper) := env.find? name | none
    let .lam _ _ result _ := helper.value | none
    return ← update env request (← type.constName?) (result.instantiate1 request)
  let (test, claim) ← implication body
  if test.isAppOf ``Eq then
    let_expr Eq _ response value := test | none
    let_expr Reglur.Effect.returned _ _ arg := response | none
    guard (arg == effect)
    let lines ← paired env request effect claim <|> appendRecord env request effect claim
    return [{ when := s!"If the response is {← enumValue env value}", requirements := lines }]
  let_expr Ne _ response value := test | none
  let_expr Reglur.Effect.returned _ _ arg := response | none
  guard (arg == effect)
  let heading := s!"If the response is not {← enumValue env value}"
  if let some lines := unchanged env request effect claim then
    return [{ when := heading, requirements := lines }]
  let_expr Eq _ after before := claim | none
  let_expr Reglur.Effect.after _ _ result := after | none
  guard (result == effect)
  let type ← beforeOf env request before
  return [{ when := heading, requirements := [s!"The {words type} must stay the same."] }]

/- Decision tables. Specialise the actual match expression at each constructor.
   Never assume that the written order of the alternatives is constructor order. -/
private abbrev ReadM := OptionT MetaM

private def requireSome (value : Option α) : ReadM α :=
  OptionT.mk (pure value)

private def specialise (matcher : MatcherApp) (args : Array Expr) : ReadM Expr := do
  guard (args.size == matcher.discrs.size)
  let .reduced value ← reduceMatcher? {matcher with discrs := args}.toExpr | failure
  return value

/- An activity follows a chain of early returns. Specialise an Option match
   at the actual results of its guard function, without running a sample model. -/
private def responseLabel (answer : Expr) : ReadM String := do
  let env ← getEnv
  let some name := answer.getAppFn.constName? | failure
  let some (.ctorInfo ctor) := env.find? name | failure
  let mut parts := [s!"“{(words name).capitalize}”"]
  for field in answer.getAppArgs.extract ctor.numParams do
    if let some label := enumValue env field then parts := parts ++ [label]
  return String.intercalate " · " parts

private def actionResponse (e : Expr) : ReadM String := do
  let_expr Reglur.Outcome.mk _ _ _ answer _ _ := ← whnf e | failure
  responseLabel answer

/-- Read a choice inside the returned value. Only unfold the immediate helper;
do not recurse through arbitrary model computations or sample its inputs. -/
def responseChoices (value : Expr) : MetaM (Option (List String)) :=
  lambdaTelescope value fun _ body => OptionT.run do
    let_expr Reglur.Outcome.mk _ _ _ answer _ _ := ← whnf body | failure
    let choice ← if answer.isAppOf ``ite || (← matchMatcherApp? answer).isSome then pure answer
      else OptionT.mk (unfoldDefinition? answer)
    if choice.isAppOf ``ite then
      let_expr ite _ _ _ yes no := choice | failure
      return [← responseLabel yes, ← responseLabel no]
    let some matcher ← matchMatcherApp? choice | failure
    let #[subject] := matcher.discrs | failure
    let env ← getEnv
    let some (.inductInfo enum) := env.find? (← requireSome (← inferType subject).constName?) | failure
    guard (enum.numParams == 0 && enum.numIndices == 0 && enum.levelParams.isEmpty && !enum.ctors.isEmpty)
    enum.ctors.mapM fun name => do
      let some (.ctorInfo ctor) := env.find? name | failure
      guard (ctor.numFields == 0)
      responseLabel (← specialise matcher #[mkConst name])

private def timeTerm (e : Expr) : MetaM Bool := do
  let some name := (← inferType e).constName? | return false
  return ["Time", "Moment", "Timestamp"].contains name.getString!

private partial def guardTerm (e : Expr) : ReadM String := do
  let env ← getEnv
  if let .fvar id := e then
    let decl ← id.getDecl
    if decl.userName == `as then
      let some role := decl.type.constName? | failure
      return "requesting " ++ words role
    return words decl.userName
  if let .const name _ := e then
    if ← timeTerm e then
      if words name == "opens" then return "opening time"
      if words name == "closes" then return "closing time"
    return words name
  if let .app (.const name _) obj := e then
    if (env.getProjectionFnInfo? name).isSome || (← inferType obj).isConstOf name.getPrefix then
      if ← timeTerm e then
        if words name == "clock" && (← guardTerm obj) == "model" then return "current time"
        if ["begins", "start"].contains (words name) then return s!"{← guardTerm obj} start time"
      return s!"{← guardTerm obj} {words name}"
  match_expr (meta := false) e with
  | OfNat.ofNat _ n inst =>
    guard (inst.isAppOf ``instOfNatNat)
    return toString (← requireSome n.rawNatLit?)
  | _ => failure

private def quantity (e : Expr) : ReadM String := do
  let term ← guardTerm e
  return if term.toNat?.isSome then term else "the " ++ term

private partial def guardReading (e : Expr) : ReadM String := do
  match_expr (meta := false) e with
  | Bool.or a b => return s!"{← guardReading a} or {← guardReading b}"
  | Decidable.decide p _ => guardReading p
  | LT.lt _ inst a b =>
    guard (inst.isConstOf ``instLTNat)
    let relation := if ← timeTerm a then "before" else "less than"
    return s!"{← quantity a} {relation} {← quantity b}"
  | LE.le _ inst a b =>
    guard (inst.isConstOf ``instLENat)
    let relation := if ← timeTerm a then "at or before" else "at most"
    return s!"{← quantity a} {relation} {← quantity b}"
  | GT.gt _ inst a b =>
    guard (inst.isConstOf ``instLTNat)
    let relation := if ← timeTerm a then "after" else "greater than"
    return s!"{← quantity a} {relation} {← quantity b}"
  | _ => failure

private def positiveQuestion (e : Expr) : ReadM String := do
  match_expr (meta := false) e with
  | Bool.not predicate =>
    let some name := predicate.getAppFn.constName? | failure
    let args ← predicate.getAppArgs.mapM guardTerm
    let subject ← match args with
      | #[arg] | #["model", arg] => pure arg
      | _ => failure
    let adjective := words name
    if adjective.startsWith "valid " && (" " ++ subject).endsWith (adjective.drop 5).toString then
      return s!"Is the {subject} valid?"
    guard (!adjective.contains ' ')
    return s!"Is the {subject} {adjective}?"
  | bne _ inst a b =>
    guard (inst.isAppOf ``instBEqOfDecidableEq)
    if a.isAppOf ``HMod.hMod then
      let_expr HMod.hMod _ _ _ modInst x divisor := a | failure
      guard (modInst.isAppOf ``instHMod && modInst.appArg!.isConstOf ``Nat.instMod)
      guard ((← whnfD b).rawNatLit? == some 0)
      let amount ← requireSome (← whnfD divisor).rawNatLit?
      guard (amount > 0)
      return s!"Is the {← guardTerm x} a multiple of {amount}?"
    return s!"Is {← quantity b} the same as {← quantity a}?"
  | _ => failure

private def guardText (test : Expr) : MetaM (String × Bool) := do
  let cond ← match_expr (meta := false) test with
    | Eq _ cond truth => pure (if truth.isConstOf ``Bool.true then cond else test)
    | _ => pure test
  if let some question ← (positiveQuestion cond).run then return (question, true)
  if let some reading ← (guardReading cond).run then return (s!"Is {reading}?", false)
  return (s!"`{(← ppExpr cond).pretty}`", false)

private partial def actionBranches (e : Expr) : ReadM Json := do
  let e := e.headBeta
  if e.isAppOf ``ite then
    let_expr ite _ test _ yes no := e | failure
    let (question, negative) ← guardText test
    return questionNode question negative (answerNode (← actionResponse yes)) (← actionBranches no)
  let some matcher ← matchMatcherApp? e | return answerNode (← actionResponse e)
  let #[subject] := matcher.discrs | failure
  let_expr Option type := ← inferType subject | failure
  let body ← unfoldDefinition? subject
  let mut rest := body.headBeta
  let mut rows := []
  while true do
    let_expr ite _ test _ yes no := rest | break
    let_expr Option.some _ _ := yes | failure
    let (question, negative) ← guardText test
    let answer := answerNode (← actionResponse (← specialise matcher #[yes]))
    rows := (question, negative, answer) :: rows
    rest := no
  if rest.isAppOf ``Option.none then
    let last ← actionBranches (← specialise matcher #[rest])
    return rows.foldl (fun next (q, neg, answer) => questionNode q neg answer next) last
  guard rows.isEmpty
  let some name := type.constName? | failure
  let absent ← mkAppOptM ``Option.none #[some type]
  let missing ← actionResponse (← specialise matcher #[absent])
  let question := s!"`{(← ppExpr subject).pretty} = none`"
  let lookup ← match_expr (meta := false) rest with
    | List.find? _ pred _ => do
      let .lam _ _ body _ := pred | pure none
      let_expr BEq.beq _ inst key input := body | pure none
      let some field := fieldOf (← getEnv) (mkBVar 0) key | pure none
      if inst.isAppOf ``instBEqOfDecidableEq && input.isFVar then
        pure (some s!"Is there a {words name} with this {words field}?")
      else pure none
    | _ => pure none
  let binder := Name.mkSimple name.getString!.decapitalize
  OptionT.mk <| withLocalDeclD binder type fun item => OptionT.run do
    let found ← specialise matcher #[← mkAppM ``Option.some #[item]]
    return questionNode (lookup.getD question) lookup.isSome (answerNode missing) (← actionBranches found)

def actionOutcomes (value : Expr) : MetaM (Option Json) := do
  lambdaTelescope value fun _ body => do
    (actionBranches body).run

def actionActivity (value : Expr) : MetaM (Option Json) := do
  return (← actionOutcomes value).filter fun graph => !(graph.getObjValD "guard").isNull

private def lookupKey (env : Environment) (request e : Expr) : Option (Domain.Collection × String) := do
  let .app (.app (.const lookup []) before) input := e | none
  let _ ← beforeOf env request before
  let some (.defnInfo d) := env.find? lookup | none
  let_expr List.find? _ pred rows := (mkApp2 d.value before input).headBeta | none
  let col ← collection env before rows
  let .lam _ _ body _ := pred | none
  let_expr BEq.beq _ inst key value := body | none
  guard (inst.isAppOf ``instBEqOfDecidableEq && fieldOf env (mkBVar 0) key == some col.key && value == input)
  return (col, ← requestField env request input)

private def literalValue (env : Environment) (e : Expr) : Option String :=
  match e with
  | .lit (.strVal text) => some (Json.str text).compress
  | _ => enumValue env e

private def compareTerm (env : Environment) (request : Expr) (objects : List (Expr × String))
    (e : Expr) : Option String := do
  if let some v := literalValue env e then return v
  if let some name := requestField env request e then return "the " ++ name
  for (obj, label) in objects do
    if let some field := fieldOf env obj e then return s!"the {label} {words field}"
  let_expr OfNat.ofNat _ n inst := e | none
  guard (inst.isAppOf ``instOfNatNat)
  return toString (← n.rawNatLit?)

private partial def condition (term : Expr → Option String) (test : Expr) : Option String := do
  match_expr (meta := false) test with
  | Eq _ a b => return s!"{← term a} is {← term b}"
  | LT.lt _ inst a b =>
    guard (inst.isConstOf ``instLTNat)
    return s!"{← term a} is less than {← term b}"
  | Or a b => return s!"{← condition term a} or {← condition term b}"
  | _ => none

private def responseName (env : Environment) (fallback : Option Expr) (e : Expr) : Option String := do
  if let some other := fallback then
    if e.isAppOf ``Option.none then return ← enumValue env other
    let_expr Option.some _ answer := e | none
    return ← enumValue env answer
  enumValue env e

private partial def branches (term response : Expr → Option String) (e : Expr)
    (stateCase : Expr → String → Option StateCase := fun _ _ => none) : Option (List Decision) := do
  if e.isAppOf ``ite then
    let_expr ite _ test _ yes no := e | none
    let text := (← condition term test).capitalize
    return ⟨text, ← response yes, stateCase yes text⟩ :: (← branches term response no stateCase)
  return [⟨"Otherwise", ← response e, stateCase e "Otherwise"⟩]

private def table (heading : String) (rows : List Decision) : Clauses :=
  [{ when := heading, requirements := ["The first matching row gives the expected response."], decisions := rows }]

-- A lookup by key, then a match on the current and requested values of an
-- enumeration. The outer rule can restrict the requested value by = or ≠.
private def statusTable (env : Environment) (helper : Name) (request test : Expr) (outer : MatcherApp)
    (col : Domain.Collection) (key : String) (item : Expr) : ReadM Clauses := do
  let missing ← specialise outer #[mkApp (mkConst ``Option.none [.zero]) (mkConst col.entity)]
  let found ← specialise outer #[← mkAppM ``Option.some #[item]]
  let some inner ← matchMatcherApp? found | failure
  let #[current, wanted] := inner.discrs | failure
  let targetField ← requireSome (fieldOf env request wanted)
  let some (.inductInfo enum) := env.find? (← requireSome (← inferType current).constName?) | failure
  guard (enum.numParams == 0 && enum.numIndices == 0 && enum.levelParams.isEmpty &&
    enum.ctors.length ≤ 8 && (← inferType wanted).isConstOf enum.name)
  let field ← requireSome (fieldOf env item current)
  let property := words field
  let update : Option StateUpdate := do
    let identity ← fieldOf env request outer.discrs[0]!.appArg!
    return StateUpdate.mk helper col.field identity field targetField
  guard (words targetField == "target" || words targetField == property)
  let label := enumValue env
  let (heading, targets) ← if test.isConstOf ``True then pure ("", enum.ctors) else do
    let .app (.app _ target) excluded := test | failure
    guard (wanted == target && (test.isAppOf ``Eq || test.isAppOf ``Ne))
    guard (enum.ctors.contains (← requireSome excluded.constName?))
    let mode := if test.isAppOf ``Eq then "is" else "is not"
    pure (s!"If the requested {property} {mode} {← requireSome (label excluded)}",
      enum.ctors.filter fun name => (mkConst name == excluded) == test.isAppOf ``Eq)
  let missingKey := if key == words col.key then fieldLabel env col.key else key
  let mut rows := [Decision.mk s!"No {words col.entity} has the specified {missingKey}" (← requireSome (label missing)) none]
  for name in enum.ctors do
    let some (.ctorInfo ctor) := env.find? name | failure
    guard (ctor.numFields == 0)
  for name in enum.ctors do
    let value := mkConst name
    let start := s!"The current {property} is {← requireSome (label value)}"
    for next in targets do
      let endValue := mkConst next
      let text ← if targets.length == 1 then pure start else
        pure s!"{start} and the requested {property} is {← requireSome (label endValue)}"
      let result ← specialise inner #[value, endValue]
      let cases ← requireSome (branches (compareTerm env request [(item, words col.entity)]) label result
        fun answer guard => do return ⟨← update, name, next, ← enumName env answer, guard⟩)
      for c in cases do
        let suffix := if c.condition == "Otherwise" then "" else " and " ++ c.condition.decapitalize
        rows := rows ++ [{ c with condition := text ++ suffix }]
  return table heading rows

-- Two lookups followed by an ordered chain of refusal conditions.
private def pairTable (env : Environment) (request fallback : Expr) (outer : MatcherApp)
    (col : Domain.Collection) (left right : String) (a b : Expr) : ReadM Clauses := do
  let absent := mkApp (mkConst ``Option.none [.zero]) (mkConst col.entity)
  let first ← mkAppM ``Option.some #[a]
  let second ← mkAppM ``Option.some #[b]
  let missing ← specialise outer #[absent, absent]
  guard ((← specialise outer #[absent, second]) == missing && (← specialise outer #[first, absent]) == missing)
  let result ← specialise outer #[first, second]
  let item := words col.entity
  let response := responseName env (some fallback)
  let term := compareTerm env request [(a, left ++ " " ++ item), (b, right ++ " " ++ item)]
  let rows ← requireSome (branches term response result)
  let reason := s!"The {left} {item} or the {right} {item} does not exist"
  return table "" (⟨reason, ← requireSome (response missing), none⟩ :: rows)

private def decisionTable (env : Environment) (request effect body : Expr) : ReadM Clauses := do
  let (test, claim) := (implication body).getD (mkConst ``True, body)
  let_expr Eq _ actual expected := claim | failure
  if actual == effect && test.isConstOf ``True && expected.isAppOf ``ite then
    return table "" (← requireSome (branches (compareTerm env request []) (literalValue env) expected))
  let_expr Reglur.Effect.returned _ _ arg := actual | failure
  guard (arg == effect)
  let (helper, fallback) := match_expr expected with
    | Option.getD _ x y => (x, some y)
    | _ => (expected, none)
  let .app (.const name []) input := helper | failure
  guard (input == request)
  let some (.defnInfo d) := env.find? name | failure
  let some outer ← matchMatcherApp? (mkApp d.value request).headBeta | failure
  let some lookup := outer.discrs[0]? | failure
  let (col, key) ← requireSome (lookupKey env request lookup)
  let type := mkConst col.entity
  match outer.discrs, fallback with
  | #[_], none => OptionT.mk <| withLocalDeclD `item type fun item =>
    (statusTable env name request test outer col key item).run
  | #[_, other], some defaultResponse =>
    guard (test.isConstOf ``True)
    let (second, key') ← requireSome (lookupKey env request other)
    guard (col.field == second.field)
    OptionT.mk <| withLocalDeclD `first type fun a => withLocalDeclD `second type fun b =>
      (pairTable env request defaultResponse outer col key key' a b).run
  | _, _ => failure

private def responseTable (env : Environment) (request : Expr) (m : Meaning) : ReadM (List Decision) := do
  guard m.responses.isSome
  let name := m.declaration.getPrefix ++ `response
  let some (.defnInfo d) := env.find? name | failure
  let some outer ← matchMatcherApp? (mkApp d.value request).headBeta | failure
  let #[lookup] := outer.discrs | failure
  let (col, key) ← requireSome (lookupKey env request lookup)
  let [c] ← OptionT.mk <| withLocalDeclD `item (mkConst col.entity) fun item =>
    (statusTable env name request (mkConst ``True) outer col key item).run | failure
  return c.decisions

private def translate (kind : String) (value : Expr) : MetaM (Option Clauses) := do
  let env ← getEnv
  lambdaTelescope value fun args body => do
    match kind, args with
    | "invariant", #[book] => return invariant env book body
    | "transition", #[before, after] => return transition env before after body
    | "rule", #[request, effect] =>
      if let some reading := rule env request effect body then
        let clauses ← reading.mapM fun c => do
          let some m := c.meaning | return c
          let some rows ← (responseTable env request m).run | return c
          return { c with meaning := some { m with responseTable := rows } }
        return some clauses
      (decisionTable env request effect body).run
    | _, _ => return none

def describe (kind : String) (value : Expr) : MetaM (Option Clauses) := do
  let some clauses ← translate kind value | return none
  for clause in clauses do
    for sentence in clause.requirements ++ clause.groups.flatMap (·.lines) do
      if ((sentence.splitOn " ").filter (!·.isEmpty)).length > 25 then return none
  return some clauses

end Reglur.Reading
