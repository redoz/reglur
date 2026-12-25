import Reglur.Reading.Laws
import Reglur.Reading.Effects

/-! Recognise a complete rule, including the conditions that limit its scope. -/

namespace Reglur.Reading

open Lean Meta
open Recognize

-- Stateless decisions on a list of choices. Preserve both positive and
-- negative membership tests; a missing choice is not an empty list.
private def choiceCondition (env : Environment) (request test : Expr) : Option String := do
  if test.isAppOf ``Eq then
    let (field, empty) ← equality env test
    guard (empty.isAppOf ``List.nil)
    return s!"the list of {words (← fieldOf env request field)} is empty"
  let_expr And first second := test
    | none
  let_expr Membership.mem _ _ _ _ a := first
    | none
  let rows ← memberOf first a
  let field ← fieldOf env request rows
  let negative := second.isAppOf ``Not
  let check := if negative then second.appArg! else second
  let_expr Membership.mem _ _ _ _ b := check
    | none
  guard ((← memberOf check b) == rows)
  let join := if negative then "but not" else "and"
  return s!"the list of {words field} includes {← enumValue env a} {join} {← enumValue env b}"

-- A field may have a bound with an optional upper limit. Check the actual
-- comparison and the default for an absent limit before describing it.
private def optionalLimit (env : Environment) (row test : Expr) : Option String := do
  let .app (.const predicate _) bound := test
    | none
  let field ← fieldOf env row bound
  let some (.defnInfo info) := env.find? predicate
    | none
  let .lam _ _ body _ := info.value
    | none
  let_expr LE.le _ inst lower limit := body
    | none
  guard (inst.isConstOf ``instLENat)
  let_expr Option.getD _ upper fallback := limit
    | none
  guard (fallback == lower)
  let lo := words (← fieldOf env (mkBVar 0) lower)
  let hi := words (← fieldOf env (mkBVar 0) upper)
  return s!"if the {hi} {words field} exists, the {lo} {words field} must not exceed it."

private partial def rowConditions (env : Environment) (book body : Expr)
    : Option (List String) := do
  if body.isAppOf ``And then
    let_expr And a b := body
      | none
    return (← rowConditions env book a) ++ (← rowConditions env book b)
  let row := mkBVar 0
  if let some line := optionalLimit env row body then return [line]
  let_expr Membership.mem _ _ _ _ value := body
    | none
  let rows ← memberOf body value
  let name := words (← fieldOf env row value)
  if let some field := fieldOf env row rows then
    return [s!"the {name} must be one of its {words field}."]
  let (field, records) ← mappedField env rows
  let col ← collection env book records
  return [s!"the {name} must match a {words field} in the list of {words col.field}."]

private partial def domainConditions (env : Environment) (book body : Expr)
    : Option (List ConditionGroup) := do
  if let .letE _ _ value rest _ := body then
    return ← domainConditions env book (rest.instantiate1 value)
  if body.isAppOf ``And then
    let_expr And a b := body
      | none
    return (← domainConditions env book a) ++ (← domainConditions env book b)
  if let some (field, rows) := uniqueField env body then
    let col ← collection env book rows
    return [⟨"", [s!"Each {words col.entity} must have a unique {words field}."]⟩]
  let .forallE _ _ rest _ := body
    | none
  let (mem, conditions) ← implication rest
  let col ← collection env book (← memberOf mem (mkBVar 0))
  let lines ← rowConditions env book conditions
  let heading := s!"For each {words col.entity}"
  if let [line] := lines then return [⟨"", [s!"{heading}, {line}"]⟩]
  return [⟨heading, lines.map String.capitalize⟩]

private def domainClause (groups : List ConditionGroup) (fails : Bool) (label : String) : Clause :=
  let lines := groups.flatMap (·.lines)
  let heading :=
    if !fails then
      "If all these conditions hold"
    else if lines.length == 1 then
      "If this condition fails"
    else
      "If any of these conditions fails"
  let hasHeading := groups.any (!·.heading.isEmpty)
  let plain := if hasHeading then [] else lines
  {
    when := s!"{heading}, the response must be {label}"
    requirements := plain
    groups := if hasHeading then groups else []
    outcome := some ⟨plain, fails, label⟩
  }

private def numericCondition (env : Environment) (request test : Expr) : Option String := do
  let (field, relation, value) ←
    match_expr (meta := false) test with
    | Eq _ a b =>
      let (field, value) := fieldFirst env a b
      some (field, "is", value)
    | Ne _ a b =>
      let (field, value) := fieldFirst env a b
      some (field, "differs from", value)
    | LT.lt _ inst a b => do
      guard (inst.isConstOf ``instLTNat)
      pure (a, "is less than", b)
    | LE.le _ inst a b => do
      guard (inst.isConstOf ``instLENat)
      pure (b, "is at least", a)
    | _ => none
  let_expr OfNat.ofNat _ n inst := value
    | none
  guard (inst.isAppOf ``instOfNatNat)
  return s!"the {words (← fieldOf env request field)} {relation} {← n.rawNatLit?}"

private def stateless (env : Environment) (request response body : Expr) : Option Clauses := do
  let (test, claim) ← implication body
  if let some clauses := conditional env request test claim none (some response) then
    return clauses
  if test.isAppOf ``Ne && test.getAppArgs[1]? == some response then
    let_expr Ne _ _ value := test
      | none
    return [domainClause (← domainConditions env request claim) true (← enumValue env value)]
  let (answer, value) ← equality env claim
  guard (answer == response)
  let label ← enumValue env value
  if let some condition :=
      choiceCondition env request test <|> numericCondition env request test then
    return [{
      when := s!"If {condition}"
      requirements := [s!"The response must be {label}."]
      outcome := some ⟨[condition.capitalize], false, label⟩
    }]
  let .app (.const predicate _) arg := test
    | none
  guard (arg == request)
  let some (.defnInfo info) := env.find? predicate
    | none
  let .lam _ _ conditions _ := info.value
    | none
  return
    [domainClause (← domainConditions env request (conditions.instantiate1 request)) false label]

-- Recognise the two directions of a list inclusion separately. A list
-- computed from the request keeps its name, just like an ordinary field.
private def listInclusion (env : Environment) (request answer body : Expr) : Option Clauses := do
  let listName := fun (rows : Expr) => do
    let .app (.const name _) arg := rows
      | none
    guard (arg == request)
    let title := words name
    return if title.startsWith "in " then title else s!"in the list of {title}"
  if let .app (.app (.const predicate _) rows) result := body then
    guard (result == answer)
    let some (.defnInfo info) := env.find? predicate
      | none
    let fields ← preservedFields env rows answer (mkApp2 info.value rows answer).headBeta
    return [{
      when := s!"For each entry {← listName rows}"
      requirements := [s!"The result must contain an entry with the same {fields}."]
    }]
  let .forallE _ _ rest _ := body
    | none
  let (mem, check) ← implication rest
  guard ((← memberOf mem (mkBVar 0)) == answer)
  let_expr Membership.mem _ _ _ _ value := check
    | none
  let (field, rows) ← mappedField env (← memberOf check value)
  guard (fieldOf env (mkBVar 0) value == some field)
  return [{
    when := "For each entry in the result"
    requirements := [s!"There must be an entry {← listName rows} with the same {words field}."]
  }]

private def computedUpdate (env : Environment) (request effect body : Expr) : Option Clauses := do
  let_expr Eq _ after computation := body
    | none
  let_expr Reglur.Effect.after type _ owner := after
    | none
  guard (owner == effect)
  let .app (.const name []) input := computation
    | none
  guard (input == request)
  let some (.defnInfo helper) := env.find? name
    | none
  let .lam _ _ result _ := helper.value
    | none
  update env request (← type.constName?) (result.instantiate1 request)

private def responseEffect (env : Environment) (request effect body : Expr) : Option Clauses := do
  let (test, claim) ← implication body
  if test.isAppOf ``Eq then
    let (response, value) ← equality env test
    let_expr Reglur.Effect.returned _ _ arg := response
      | none
    guard (arg == effect)
    let lines ← paired env request effect claim <|> appendRecord env request effect claim
    return [{ when := s!"If the response is {← enumValue env value}", requirements := lines }]
  let_expr Ne _ response value := test
    | none
  let_expr Reglur.Effect.returned _ _ arg := response
    | none
  guard (arg == effect)
  let heading := s!"If the response is not {← enumValue env value}"
  if let some lines := unchanged env request effect claim then
    return [{ when := heading, requirements := lines }]
  let_expr Eq _ after before := claim
    | none
  let_expr Reglur.Effect.after _ _ result := after
    | none
  guard (result == effect)
  let type ← beforeOf env request before
  return [{ when := heading, requirements := [s!"The {words type} must stay the same."] }]

private def preservation (env : Environment) (request effect body : Expr) : Option Clauses := do
  let lines ← unchanged env request effect body
  return [{ when := "", requirements := lines }]

def Recognize.rule (env : Environment) (request effect body : Expr) : Option Clauses :=
  stateless env request effect body <|> listInclusion env request effect body
    <|> prependRecord env request effect body <|> unchangedDecision env request effect body
    <|> preservation env request effect body <|> computedUpdate env request effect body
    <|> responseEffect env request effect body

end Reglur.Reading
