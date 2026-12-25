import Reglur.Reading.Expressions

/-! Build decision tables by specialising checked matches at each possible input. -/

namespace Reglur.Reading

open Lean Meta
open Recognize

private def lookupKey (env : Environment) (request e : Expr)
    : Option (Domain.Collection × String) := do
  let .app (.app (.const lookup []) before) input := e
    | none
  let _ ← beforeOf env request before
  let some (.defnInfo d) := env.find? lookup
    | none
  let_expr List.find? _ pred rows := (mkApp2 d.value before input).headBeta
    | none
  let col ← collection env before rows
  let .lam _ _ body _ := pred
    | none
  let_expr BEq.beq _ inst key value := body
    | none
  guard
    (inst.isAppOf ``instBEqOfDecidableEq && fieldOf env (mkBVar 0) key == some col.key
      && value == input)
  return (col, ← requestField env request input)

private def literalValue (env : Environment) (e : Expr) : Option String :=
  match e with
  | .lit (.strVal text) => some (Json.str text).compress
  | _ => enumValue env e

private def compareTerm
    (env : Environment) (request : Expr) (objects : List (Expr × String)) (e : Expr)
    : Option String := do
  if let some v := literalValue env e then return v
  if let some name := requestField env request e then return "the " ++ name
  for (obj, label) in objects do
    if let some field := fieldOf env obj e then return s!"the {label} {words field}"
  let_expr OfNat.ofNat _ n inst := e
    | none
  guard (inst.isAppOf ``instOfNatNat)
  return toString (← n.rawNatLit?)

private partial def condition (env : Environment) (term : Expr → Option String) (test : Expr)
    : Option String := do
  match_expr (meta := false) test with
  | Eq _ a b =>
    let (field, value) := fieldFirst env a b
    return s!"{← term field} is {← term value}"
  | LT.lt _ inst a b =>
    guard (inst.isConstOf ``instLTNat)
    return s!"{← term a} is less than {← term b}"
  | Or a b => return s!"{← condition env term a} or {← condition env term b}"
  | _ => none

private def responseName (env : Environment) (fallback : Option Expr) (e : Expr)
    : Option String := do
  if let some other := fallback then
    if e.isAppOf ``Option.none then return ← enumValue env other
    let_expr Option.some _ answer := e
      | none
    return ← enumValue env answer
  enumValue env e

private partial def branches
    (env : Environment) (term response : Expr → Option String) (e : Expr)
    (stateCase : Expr → String → Option StateCase := fun _ _ => none)
    : Option (List Decision) := do
  if e.isAppOf ``ite then
    let_expr ite _ test _ yes no := e
      | none
    let text := (← condition env term test).capitalize
    return ⟨text, ← response yes, stateCase yes text⟩ :: (← branches env term response no stateCase)
  return [⟨"Otherwise", ← response e, stateCase e "Otherwise"⟩]

private def table (heading : String) (rows : List Decision) : Clauses := [{
  when := heading
  requirements := ["The first matching row gives the expected response."]
  decisions := rows
}]

private def requestedValues
    (env : Environment) (property : String) (values : List Name) (wanted test : Expr)
    : ReadM (String × List Name) := do
  if test.isConstOf ``True then return ("", values)
  let (left, right, equal) ←
    match_expr (meta := false) test with
    | Eq _ target value => pure (target, value, true)
    | Ne _ target value => pure (target, value, false)
    | _ => failure
  let (target, value) := fieldFirst env left right
  guard (wanted == target && values.contains (← requireSome value.constName?))
  let relation := if equal then "is" else "is not"
  let label ← requireSome (enumValue env value)
  let targets := values.filter fun name => (mkConst name == value) == equal
  return (s!"If the requested {property} {relation} {label}", targets)

private def underCondition (condition : String) (row : Decision) : Decision :=
  let combined :=
    if row.condition == "Otherwise" then
      condition
    else
      condition ++ " and " ++ row.condition.decapitalize
  { row with condition := combined }

private def statusTable
    (env : Environment) (helper : Name) (request test : Expr) (outer : MatcherApp)
    (col : Domain.Collection) (key : String) (item : Expr)
    : ReadM Clauses := do
  let missing ← specialise outer #[mkApp (mkConst ``Option.none [.zero]) (mkConst col.entity)]
  let found ← specialise outer #[← mkAppM ``Option.some #[item]]
  let some inner ← matchMatcherApp? found
    | failure
  let #[current, wanted] := inner.discrs
    | failure
  let targetField ← requireSome (fieldOf env request wanted)
  let enum ← enumeration current
  guard (enum.ctors.length ≤ 8 && (← inferType wanted).isConstOf enum.name)
  let field ← requireSome (fieldOf env item current)
  let property := words field
  guard (words targetField == "target" || words targetField == property)
  let (heading, targets) ← requestedValues env property enum.ctors wanted test
  let update : Option StateUpdate := do
    let lookup ← outer.discrs[0]?
    let .app _ input := lookup
      | none
    let identity ← fieldOf env request input
    return StateUpdate.mk helper col.field identity field targetField
  let label := enumValue env
  let term := compareTerm env request [(item, words col.entity)]
  let missingKey := if key == words col.key then fieldLabel env col.key else key
  let mut rows : Array Decision := #[{
    condition := s!"No {words col.entity} has the specified {missingKey}"
    response := ← requireSome (label missing)
  }]
  for previous in enum.ctors do
    let start := s!"The current {property} is {← requireSome (label (mkConst previous))}"
    for requested in targets do
      let condition ←
        if targets.length == 1 then
          pure start
        else do
          let target ← requireSome (label (mkConst requested))
          pure s!"{start} and the requested {property} is {target}"
      let result ← specialise inner #[mkConst previous, mkConst requested]
      let stateCase := fun answer condition => do
        return StateCase.mk (← update) previous requested (← enumName env answer) condition
      let cases ← requireSome (branches env term label result stateCase)
      for row in cases do
        rows := rows.push (underCondition condition row)
  return table heading rows.toList

-- Two lookups followed by an ordered chain of refusal conditions.
private def pairTable
    (env : Environment) (request fallback : Expr) (outer : MatcherApp) (col : Domain.Collection)
    (left right : String) (a b : Expr)
    : ReadM Clauses := do
  let absent := mkApp (mkConst ``Option.none [.zero]) (mkConst col.entity)
  let first ← mkAppM ``Option.some #[a]
  let second ← mkAppM ``Option.some #[b]
  let missing ← specialise outer #[absent, absent]
  guard
    ((← specialise outer #[absent, second]) == missing
      && (← specialise outer #[first, absent]) == missing)
  let result ← specialise outer #[first, second]
  let item := words col.entity
  let response := responseName env (some fallback)
  let term := compareTerm env request [(a, left ++ " " ++ item), (b, right ++ " " ++ item)]
  let rows ← requireSome (branches env term response result)
  let reason := s!"The {left} {item} or the {right} {item} does not exist"
  return table "" (⟨reason, ← requireSome (response missing), none⟩ :: rows)

def Recognize.decisionTable (env : Environment) (request effect body : Expr) : ReadM Clauses := do
  let (test, claim) := (implication body).getD (mkConst ``True, body)
  let_expr Eq _ actual expected := claim
    | failure
  if actual == effect && test.isConstOf ``True && expected.isAppOf ``ite then
    return table ""
      (← requireSome (branches env (compareTerm env request []) (literalValue env) expected))
  let_expr Reglur.Effect.returned _ _ arg := actual
    | failure
  guard (arg == effect)
  let (helper, fallback) :=
    match_expr expected with
    | Option.getD _ x y => (x, some y)
    | _ => (expected, none)
  let .app (.const name []) input := helper
    | failure
  guard (input == request)
  let some (.defnInfo d) := env.find? name
    | failure
  let some outer ← matchMatcherApp? (mkApp d.value request).headBeta
    | failure
  let some lookup := outer.discrs[0]?
    | failure
  let (col, key) ← requireSome (lookupKey env request lookup)
  let type := mkConst col.entity
  match outer.discrs, fallback with
  | #[_], none =>
    OptionT.mk <| withLocalDeclD `item type fun item =>
      (statusTable env name request test outer col key item).run
  | #[_, other], some defaultResponse =>
    guard (test.isConstOf ``True)
    let (second, key') ← requireSome (lookupKey env request other)
    guard (col.field == second.field)
    OptionT.mk <| withLocalDeclD `first type fun a =>
      withLocalDeclD `second type fun b =>
        (pairTable env request defaultResponse outer col key key' a b).run
  | _, _ => failure

def Recognize.responseTable (env : Environment) (request : Expr) (m : Meaning)
    : ReadM (List Decision) := do
  guard m.responses.isSome
  let name := m.declaration.getPrefix ++ `response
  let some (.defnInfo d) := env.find? name
    | failure
  let some outer ← matchMatcherApp? (mkApp d.value request).headBeta
    | failure
  let #[lookup] := outer.discrs
    | failure
  let (col, key) ← requireSome (lookupKey env request lookup)
  let [c] ←
      OptionT.mk <| withLocalDeclD `item (mkConst col.entity) fun item =>
        (statusTable env name request (mkConst ``True) outer col key item).run
    | failure
  return c.decisions

end Reglur.Reading
