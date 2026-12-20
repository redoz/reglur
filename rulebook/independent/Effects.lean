import Readings

namespace Reglur.Publication.English
open Lean Meta Compiler

structure Context where
  env : Environment
  request : Expr
  before : Expr
  after : Expr
  returned : Expr
  snapshot : Name

private def entity (env : Environment) (ty : Name) : Option (String × String) := do
  let mark ← (marks.getState env).find? fun m => m.decl == ty && m.tag.getString! == "entity"
  let noun := words ty.getString!
  return (noun,if mark.note == "number" then noun ++ " number" else words mark.note)

private def keyField (env : Environment) (ty : Name) : Option Name := do
  let m ← (marks.getState env).find? fun m => m.decl == ty && m.tag.getString! == "entity"
  return ty ++ m.note.toName

private def Context.original (c : Context) (new old : Expr) : Option String := do
  let field ← projected c.env c.after new
  guard (old == mkApp new.appFn! c.before)
  return field

private partial def tuple (e : Expr) : List Expr :=
  if e.isAppOf ``Prod.mk then e.appFn!.appArg! :: tuple e.appArg! else [e]

private def stable (c : Context) (e : Expr) : Option (List String) := do
  let_expr Eq ty lhs rhs := e | none
  guard (ty.isAppOf ``List)
  if let some field := c.original lhs rhs then
    return [s!"The list of {field} must stay the same."]
  let_expr List.map src _ fn xs := lhs | none
  let_expr List.map _ _ other ys := rhs | none
  guard (fn == other)
  let _ ← c.original xs ys
  let ty ← src.constName?
  let (noun,key) ← entity c.env ty
  let .lam _ _ body _ := fn | none
  let fields ← (tuple body).mapM (projection c.env (mkBVar 0))
  let keyName ← keyField c.env ty
  let rest := fields.erase keyName
  guard (fields.contains keyName && !rest.isEmpty)
  let fields := enumerate (rest.map fun n => words n.getString!)
  return [s!"The same {key}s must appear in the same order.",s!"Each {noun} must keep its {fields}."]

private def appended (c : Context) (e : Expr) : Option (List String) := do
  let_expr Eq _ lhs rhs := e | none
  let_expr HAppend.hAppend _ _ _ inst old tail := rhs | none
  guard (inst.isAppOf ``instHAppendOfAppend && inst.appArg!.isAppOf ``List.instAppend)
  let list ← c.original lhs old
  let_expr List.cons t entry rest := tail | none
  let ty ← t.constName?
  guard (rest.isAppOf ``List.nil && entry.isAppOf (ty ++ `mk))
  let (noun,key) ← entity c.env ty
  let first :: fields := (getStructureFields c.env ty).toList | none
  guard (ty ++ first == (← keyField c.env ty))
  let next :: values := entry.getAppArgs.toList | none
  let_expr HAdd.hAdd _ _ _ addition count one := next | none
  guard (addition.isAppOf ``instHAdd && addition.appArg!.isConstOf ``instAddNat)
  guard (count.isAppOf ``List.length && count.appArg! == old && number one == some "1")
  let labels ← values.mapM (projected c.env c.request)
  guard (labels == fields.map (fun f => words f.getString!) && !labels.isEmpty)
  return [s!"The list of {list} must keep all previous entries in their original order.",
    s!"Exactly one new {noun} must appear at the end of the list.",
    s!"The {key} must be one more than the previous number of {list}.",
    s!"The {enumerate labels} must match the request."]

private def change (c : Context) (new old eq : Expr) : Option String := do
  let_expr Eq _ left right := eq | none
  let (verb,sum,base) ← if right == old then some ("decrease",left,new)
    else if left == new then some ("increase",right,old) else none
  let_expr HAdd.hAdd _ _ _ addition previous amount := sum | none
  guard (addition.isAppOf ``instHAdd && addition.appArg!.isConstOf ``instAddNat)
  guard (previous == base)
  return s!"{verb} by the requested {← projected c.env c.request amount}"

private def transfer (c : Context) (e : Expr) : Option (List String) := do
  let (ty,old,p) ← each e
  let (new,body) ← existsIn p
  let _ ← c.original new old
  let (noun,key) ← entity c.env ty
  let_expr And same changes := body | none
  let_expr Eq _ a b := same | none
  let id ← keyField c.env ty
  guard (a == mkApp (mkConst id) (mkBVar 1) && b == mkApp (mkConst id) (mkBVar 0))
  let_expr ite _ test₁ _ debit more := changes | none
  let_expr ite _ test₂ _ credit fixed := more | none
  let_expr Eq _ k₁ source := test₁ | none
  let_expr Eq _ k₂ destination := test₂ | none
  guard (k₁ == a && k₂ == a)
  let_expr Eq _ x y := fixed | none
  let field ← projected c.env (mkBVar 0) x
  guard (y == mkApp x.appFn! (mkBVar 1))
  let src ← projected c.env c.request source
  let dst ← projected c.env c.request destination
  let first ← change c x y debit
  let second ← change c x y credit
  let book := words c.snapshot.getString!
  return [s!"For each {noun} in the original {book}, the new {book} must contain a matching {noun} with the same {key}.",
    s!"If the {key} is the {src}, the {field} must {first}.",
    s!"Otherwise, if the {key} is the {dst}, the {field} must {second}.",
    s!"In all other cases, the {field} must stay the same."]

private def update (c : Context) (e : Expr) : Option Json := do
  let_expr ite _ test _ yes no := e | none
  let_expr Eq _ flag truth := test | none
  let .app (.const accepted _) arg := flag | none
  guard (truth.isConstOf ``Bool.true && arg == c.request && accepted.getString! == "accepted")
  guard (no == c.before && yes.isAppOf (c.snapshot ++ `mk))
  let mut unchanged := []
  let mut changes := []
  for field in getStructureFields c.env c.snapshot, value in yes.getAppArgs do
    let rows := mkApp (mkConst (c.snapshot ++ field)) c.before
    let list := words field.getString!
    if value == rows then
      unchanged := unchanged ++ [s!"The list of {list} must stay the same."]
      continue
    guard changes.isEmpty
    let_expr List.map t _ fn xs := value | none
    let ty ← t.constName?
    let (noun,key) ← entity c.env ty
    let .lam _ _ body _ := fn | none
    let_expr ite _ select _ entry other := body | none
    let_expr Eq _ id lookup := select | none
    let row := mkBVar 0
    guard (xs == rows && other == row && entry.isAppOf (ty ++ `mk))
    guard (projection c.env row id == keyField c.env ty)
    let _ ← projection c.env c.request lookup
    let mut kept := []
    let mut changed := []
    for f in getStructureFields c.env ty, arg in entry.getAppArgs do
      let label := if some (ty ++ f) == keyField c.env ty then key else words f.getString!
      if projection c.env row arg == some (ty ++ f) then kept := kept ++ [label]
      else
        let _ ← projection c.env c.request arg
        changed := changed ++ [label]
    let [what] := changed | none
    changes := [s!"Each {noun} with the specified {key} must have the requested {what}.",
      s!"These fields must stay the same for every {noun}: {String.intercalate ", " kept}.",
      s!"All other {list} must stay the same.",s!"The number and order of {list} must stay the same."]
  guard (!changes.isEmpty)
  return toJson [clause "If the request is accepted" (changes ++ unchanged),
    clause "Otherwise" [s!"The {words c.snapshot.getString!} must stay the same."]]

private def respond (test : Expr) : Option (Bool × Expr × Expr) := do
  guard (test.isAppOf ``Eq || test.isAppOf ``Ne)
  return (test.isAppOf ``Ne,test.appFn!.appArg!,test.appArg!)

private def row (test result : String) : Json :=
  Json.mkObj [("condition",test),("response",result)]

private def decision (condition : String) (rows : List Json) : Json :=
  toJson [clause condition ["The response must match the first condition that applies."] rows]

-- Substitute actual constructors into the matcher, so Lean, rather than
-- an interpretation of the order of its alternatives, selects the branch.
private def specialise (e : Expr) (inputs : Array Expr) : MetaM (Option Expr) := do
  let some m ← matchMatcherApp? e | return none
  if inputs.size != m.discrs.size then return none
  let args := m.params ++ #[m.motive] ++ inputs ++ m.alts ++ m.remaining
  let app := mkAppN (mkConst m.matcherName m.matcherLevels.toList) args
  let .reduced rhs ← reduceMatcher? app | return none
  return some rhs.headBeta

private def lookup (c : Context) (e : Expr) : Option (Name × String) := do
  let_expr List.find? ty f rows := (← expand c.env e) | none
  let name ← ty.constName?
  let _ ← projected c.env c.before rows
  let .lam _ _ predicate _ := f | none
  let_expr BEq.beq _ inst key sought := predicate | none
  guard (inst.isAppOf ``instBEqOfDecidableEq)
  guard (projection c.env (mkBVar 0) key == keyField c.env name)
  return (name,← projected c.env c.request sought)

private def states (c : Context) (rhs test : Expr) : MetaM (Option Json) := do
  let some (neg,target,limit) := respond test | return none
  let some stateType := (← inferType limit).constName? | return none
  let some label := choice c.env limit | return none
  unless projected c.env c.request target == some "target" do return none
  let some outer ← matchMatcherApp? rhs | return none
  let #[search] := outer.discrs | return none
  let some (ty,_) := lookup c search | return none
  let some (noun,key) := entity c.env ty | return none
  let absent ← mkAppOptM ``Option.none #[some (mkConst ty)]
  let some missing ← specialise rhs #[absent] | return none
  let some noRecord := choice c.env missing | return none
  withLocalDeclD `entry (mkConst ty) fun entry => do
    let some inner ← specialise rhs #[← mkAppM ``Option.some #[entry]] | return none
    let some m ← matchMatcherApp? inner | return none
    let #[current,requested] := m.discrs | return none
    let some field := projected c.env entry current | return none
    unless requested == target do return none
    let options := (← getConstInfoInduct stateType).ctors.map fun n => mkConst n
    let allowed := options.filter fun x => (x == limit) != neg
    let mut rows := [row s!"No {noun} has the specified {key}" noRecord]
    for old in options do
      let some oldName := choice c.env old | return none
      for next in allowed do
        let some nextName := choice c.env next | return none
        let condition := s!"The current {field} is {oldName}" ++
          (if allowed.length > 1 then s!" and the requested {field} is {nextName}" else "")
        let some answer ← specialise inner #[old,next] | return none
        let mut final := answer
        if answer.isAppOf ``ite then
          let_expr ite _ p _ yes no := answer | return none
          let_expr Eq _ f v := p | return none
          let some property := projected c.env entry f | return none
          let some amount := number v | return none
          let some result := choice c.env yes | return none
          rows := rows ++ [row s!"{condition} and the {noun} {property} is {amount}" result]
          final := no
        let some result := choice c.env final | return none
        rows := rows ++ [row condition result]
    let guardText := if neg then "is not" else "is"
    return some (decision s!"If the requested {field} {guardText} {label}" rows)

private partial def condition (c : Context) (sources : List (Expr × String)) (p : Expr) : Option String := do
  if p.isAppOf ``Or then
    return (← condition c sources p.appFn!.appArg!) ++ " or " ++ (← condition c sources p.appArg!)
  unless p.isAppOf ``Eq do
    let_expr LT.lt _ inst _ _ := p | none
    guard (inst.isConstOf ``instLTNat)
  let term := fun (e : Expr) => do
    if let some label := choice c.env e <|> number e then return label
    for (record,name) in sources do
      if let some field := projected c.env record e then return "the " ++ name ++ field
    none
  let verb := if p.isAppOf ``Eq then " is " else " is less than "
  return (← term p.appFn!.appArg!) ++ verb ++ (← term p.appArg!)

private def refusals (c : Context) (rhs otherwise : Expr) : MetaM (Option Json) := do
  let some m ← matchMatcherApp? rhs | return none
  let #[first,second] := m.discrs | return none
  let some (ty,a) := lookup c first | return none
  let some (other,b) := lookup c second | return none
  unless ty == other do return none
  let noun := words ty.getString!
  let absent ← mkAppOptM ``Option.none #[some (mkConst ty)]
  let result := fun (x : Expr) => do
    guard (x.isAppOf ``Option.some)
    choice c.env x.appArg!
  withLocalDeclD `first (mkConst ty) fun x => withLocalDeclD `second (mkConst ty) fun y => do
    let left ← mkAppM ``Option.some #[x]
    let right ← mkAppM ``Option.some #[y]
    let some missing ← specialise rhs #[absent,absent] | return none
    unless (← specialise rhs #[left,absent]) == some missing &&
        (← specialise rhs #[absent,right]) == some missing do return none
    let some label := result missing | return none
    let mut rows := [row s!"The {a} {noun} or the {b} {noun} does not exist" label]
    let some present ← specialise rhs #[left,right] | return none
    let sources := [(c.request,""), (x,s!"{a} {noun} "), (y,s!"{b} {noun} ")]
    let mut rest := present
    while rest.isAppOf ``ite do
      let_expr ite _ p _ yes no := rest | return none
      let some test := condition c sources p | return none
      let some answer := result yes | return none
      rows := rows ++ [row test.capitalize answer]
      rest := no
    unless rest.isAppOf ``Option.none do return none
    let some fallback := choice c.env otherwise | return none
    return some (decision "" (rows ++ [row "Otherwise" fallback]))

def effects (request result e : Expr) : MetaM (Option Json) := do
  let_expr Effect view _ := (← inferType result) | return none
  let some book := view.constName? | return none
  let some ty := (← inferType request).constName? | return none
  let env ← getEnv
  unless (getStructureFields env ty).contains `before do return none
  let c : Context := ⟨env,request,mkApp (mkConst (ty ++ `before)) request,
    ← mkAppM ``Effect.after #[result],← mkAppM ``Effect.returned #[result],book⟩
  if let some (test,claim) := implication e then
    if claim.isAppOf ``Eq && claim.appFn!.appArg! == c.returned then
      let some rhs := expand env claim.appArg! | return none
      return ← states c rhs test
  if e.isAppOf ``Eq && e.appFn!.appArg! == c.returned then
    let_expr Option.getD _ refusal fallback := e.appArg! | return none
    let some rhs := expand env refusal | return none
    return ← refusals c rhs fallback
  if e.isAppOf ``Eq && e.appFn!.appArg! == c.after then
    let some rhs := expand env e.appArg! | return none
    return update c (← zetaReduce rhs)
  let (condition,body) := match implication e with
    | none => ("",e)
    | some (test,claim) =>
      let line := do
        let (neg,x,y) ← respond test
        guard (x == c.returned)
        let tag ← choice env y
        return "If the response is " ++ (if neg then "not " else "") ++ tag
      (line.getD "",claim)
  if condition.isEmpty && body != e then return none
  if let some (test,_) := implication e then
    if test.isAppOf ``Ne && body.isAppOf ``Eq &&
        body.appFn!.appArg! == c.after && body.appArg! == c.before then
      return some (toJson [clause condition [s!"The {words book.getString!} must stay the same."]])
  let lines := transfer c body <|> appended c body <|> ((conjuncts body).mapM (stable c)).map List.flatten
  return lines.map fun xs => toJson [clause condition xs]

end Reglur.Publication.English
