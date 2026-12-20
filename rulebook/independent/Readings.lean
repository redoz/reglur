import Domain

namespace Reglur.Publication
open Lean Meta Compiler

def words (s : String) : String := Id.run do
  let mut result := ""
  for c in s.toList do
    if c.isUpper && !result.isEmpty then result := result.push ' '
    result := result.push (if c == '_' then ' ' else c.toLower)
  return result

namespace English

def clause (condition : String) (lines : List String) (rows : List Json := []) :=
  Json.mkObj [("when",condition),("requirements",toJson lines),("decisions",toJson rows)]

def enumerate (xs : List String) : String :=
  match xs.reverse with
  | [] => ""
  | [one] => one
  | last :: rest => String.intercalate ", " rest.reverse ++ " and " ++ last

def projection (env : Environment) (input e : Expr) : Option Name := do
  let .app (.const field _) arg := e.consumeMData | none
  guard (arg == input && (env.getProjectionFnInfo? field).isSome)
  return field

def projected (env : Environment) (input e : Expr) : Option String := do
  return words (← projection env input e).getString!

def choice (env : Environment) (e : Expr) : Option String := do
  let .const n _ := e.consumeMData | none
  let some (.ctorInfo ctor) := env.find? n | none
  guard (ctor.numFields == 0)
  return "“" ++ (words n.getString!).capitalize ++ "”"

def number (e : Expr) : Option String := do
  let_expr OfNat.ofNat _ n inst := e | none
  guard (inst.isAppOf ``instOfNatNat)
  return toString (← n.rawNatLit?)

def expand (env : Environment) (e : Expr) : Option Expr := do
  let some (.defnInfo d) := env.find? (← e.getAppFn.constName?) | none
  return (mkAppN d.value e.getAppArgs).headBeta

def implication (e : Expr) : Option (Expr × Expr) := do
  let .forallE _ p q _ := e | none
  guard (!q.hasLooseBVar 0)
  return (p,q.lowerLooseBVars 1 1)

def membership (e : Expr) : Option (Expr × Expr) := do
  let_expr Membership.mem _ _ inst rows x := e | none
  guard (inst.isAppOf ``List.instMembership)
  return (rows,x)

-- In the returned predicate, index zero always denotes the current entry.
def each (e : Expr) : Option (Name × Expr × Expr) := do
  let .forallE _ (.const ty _) rest _ := e | none
  let (p,q) ← implication rest
  let (rows,.bvar 0) ← membership p | none
  return (ty,rows,q)

def existsIn (e : Expr) : Option (Expr × Expr) := do
  let_expr Exists _ f := e | none
  let .lam _ _ body _ := f | none
  let_expr And p q := body | none
  let (rows,.bvar 0) ← membership p | none
  return (rows,q)

partial def conjuncts (e : Expr) : List Expr :=
  if e.isAppOf ``And then conjuncts e.appFn!.appArg! ++ conjuncts e.appArg! else [e]

def mapped (env : Environment) (e : Expr) : Option (Expr × Name) := do
  let_expr List.map _ _ f rows := e | none
  let .lam _ _ body _ := f | none
  return (rows,← projection env (mkBVar 0) body)

def unique (env : Environment) (e : Expr) : Option (Expr × Name) := do
  let_expr List.Nodup _ xs := e | none
  mapped env xs

def sameFields (env : Environment) (e : Expr) : Option (List String) :=
  (conjuncts e).mapM fun eq => do
    let_expr Eq _ a b := eq | none
    let f ← projection env (mkBVar 0) a
    guard ((← projection env (mkBVar 1) b).getString! == f.getString!)
    return words f.getString!

private def related (env : Environment) (book : Expr) (outer : String) (e : Expr) : Option Json := do
  let_expr And test all := e | none
  let_expr Iff answer someEntry := test | none
  let_expr Eq _ result tag := answer | none
  let (rows,link) ← existsIn someEntry
  let (ty,other,p) ← each all
  let (condition,fields) ← implication p
  guard (other == rows && link == condition && link.getAppArgs == #[mkBVar 0,mkBVar 1])
  let _ ← projected env book rows
  let_expr Eq _ left right := (← expand env link) | none
  let key ← projected env (mkBVar 0) left
  guard (projected env (mkBVar 1) right == some key)
  let item := words ty.getString!
  let field ← projected env (mkBVar 0) result
  let status ← choice env tag
  let names := enumerate (← sameFields env fields)
  return clause s!"For each {outer}" [
    s!"If the {field} is {status}, at least one {item} must have the same {key} as the {outer}.",
    s!"For any other {field}, no {item} may have that {key}.",
    s!"Every {item} with that {key} must match the {outer}’s {names}."]

def state (env : Environment) (book e : Expr) : Option Json := do
  if let some (rows,key) := unique env e then
    guard (rows == book)
    return clause "" [s!"No two entries may have the same {words key.getString!}."]
  let (base,scope,body) ← if let some (ty,rows,p) := each e then do
      let _ ← projected env book rows
      pure (mkBVar 0,words ty.getString!,p)
    else pure (book,"",e)
  if !scope.isEmpty && body.isAppOf ``And then return ← related env book scope body
  let (test,claim) ← implication body
  let_expr Eq _ key tag := test | none
  let_expr Eq _ field value := claim | none
  let prop ← projected env base key
  let label ← choice env tag
  let condition := if scope.isEmpty then s!"If the {prop} is {label}" else s!"For each {scope} with {prop} {label}"
  let amount ← number value <|> (projected env base value).map ("the " ++ ·)
  return clause condition [s!"The {← projected env base field} must be {amount}."]

private def memberTest (env : Environment) (request test : Expr) : Option String := do
  if test.isAppOf ``Eq then
    let_expr Eq _ rows empty := test | none
    guard (empty.isAppOf ``List.nil)
    return s!"the list of {← projected env request rows} is empty"
  let_expr And a b := test | none
  let (rows,x) ← membership a
  let negative := b.isAppOf ``Not
  let (ys,y) ← membership (if negative then b.appArg! else b)
  guard (rows == ys)
  let join := if negative then " but not " else " and "
  return s!"the list of {← projected env request rows} includes {← choice env x}{join}{← choice env y}"

private def validation (env : Environment) (book e : Expr) : Option (List String) := do
  let e := e.consumeMData
  let e := match e with
    | .letE _ _ value body _ => body.instantiate1 value
    | _ => e
  let mut lines := []
  for condition in conjuncts e do
    if let some (rows,key) := unique env condition then
      let collection ← projected env book rows
      lines := lines ++ [s!"No two {collection} have the same {words key.getString!}."]
    else
      let (ty,rows,body) ← each condition
      let _ ← projected env book rows
      let subject := "For each " ++ words ty.getString! ++ ", the "
      let item := mkBVar 0
      for part in conjuncts body do
        if let some (xs,x) := membership part then
          let field ← projected env item x
          if let some (ys,key) := mapped env xs then
            let list ← projected env book ys
            lines := lines ++ [s!"{subject}{field} matches a {words key.getString!} in the list of {list}."]
          else
            lines := lines ++ [s!"{subject}{field} is one of its {← projected env item xs}."]
        else
          guard part.isApp
          let bound := part.appArg!
          let label ← projected env item bound
          let_expr LE.le _ _ low upper := (← expand env part) | none
          let_expr Option.getD _ high fallback := upper | none
          guard (fallback == low)
          let lo ← projected env bound low
          let hi ← projected env bound high
          lines := lines ++ [s!"{subject}{lo} {label} does not exceed the {hi} {label}, if one is set."]
  return lines

private def collection (env : Environment) (request rows : Expr) : Option String := do
  if let some field := projected env request rows then return "in the list of " ++ field
  let .app (.const name _) arg := rows | none
  guard (arg == request && name.getString! == "inScope")
  return "in scope"

def response (env : Environment) (request result e : Expr) : Option Json := do
  if let some (test,claim) := implication e then
    if test.isAppOf ``Ne then
      let_expr Ne _ answer refusal := test | none
      guard (answer == result)
      let conditions ← validation env request claim
      let subject := if conditions.length == 1 then "this condition" else "any of these conditions"
      return clause s!"If {subject} fails, the response must be {← choice env refusal}" conditions
    let_expr Eq _ answer status := claim | none
    guard (answer == result)
    let label ← choice env status
    if let some text := memberTest env request test then
      return clause ("If " ++ text) [s!"The response must be {label}."]
    let lines ← validation env request (← expand env test)
    return clause s!"If all these conditions hold, the response must be {label}" lines
  let forward := !e.isForall
  let body ← if forward then expand env e else some e
  let (_,rows,p) ← each body
  if forward then
    let scope ← collection env request rows
    let (out,eqs) ← existsIn p
    guard (out == result)
    return clause s!"For each entry {scope}"
      [s!"The result must contain an entry with the same {enumerate (← sameFields env eqs)}."]
  guard (rows == result)
  let (xs,x) ← membership p
  let (ys,key) ← mapped env xs
  guard (projection env (mkBVar 0) x == some key)
  return clause "For each entry in the result"
    [s!"There must be an entry {← collection env request ys} with the same {words key.getString!}."]

end English
end Reglur.Publication
