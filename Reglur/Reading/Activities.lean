import Reglur.Reading.Expressions

/-! Derive activity diagrams from checked decisions and action handlers. -/

namespace Reglur.Reading

open Lean Meta
open Recognize

private def answerNode (response : String) := Json.mkObj [("response", response)]

private def questionNode (question : String) (negative : Bool) (answer next : Json) :=
  Json.mkObj [
    ("guard", question), ("yes", if negative then next else answer),
    ("no", if negative then answer else next), ("exit", if negative then "no" else "yes")
  ]

def activity (rows : List Decision) : Json :=
  rows.foldr
    (fun row next =>
      let answer := answerNode row.response
      if row.condition == "Otherwise" then
        answer
      else
        questionNode row.condition false answer next)
    Json.null

private def responseLabel (answer : Expr) : ReadM String := do
  let env ← getEnv
  let some name := answer.getAppFn.constName?
    | failure
  let some (.ctorInfo ctor) := env.find? name
    | failure
  let title := s!"“{(words name).capitalize}”"
  let mut details := []
  for field in answer.getAppArgs.extract ctor.numParams do
    if let some label := enumValue env field then details := details ++ [label]
  return if details.isEmpty then title else title ++ ": " ++ enumerate details

private def actionResponse (e : Expr) : ReadM String := do
  let e ← whnf e
  let_expr Reglur.Outcome.mk _ _ _ answer _ _ := e
    | responseLabel e
  responseLabel answer

private def withHandler (value : Expr) (read : Array Expr → Expr → ReadM α) : MetaM (Option α) := do
  let value ← whnf value
  forallTelescopeReducing (← inferType value) fun xs _ => (read xs (mkAppN value xs).headBeta).run

-- A projection can be stuck on a dependent choice. Reduce it separately in
-- each branch, keeping only results independent of the branch hypothesis.
private partial def responseHead (e : Expr) (project : Expr → Expr := id) : ReadM Expr := do
  let e ← whnfHeadPred e fun e => return !(e.isIte || e.isDIte || (← isMatcherApp e))
  if e.isProj then return ← responseHead e.projExpr! (project ∘ e.updateProj!)
  let_expr dite _ test inst yes no := e
    | return project e
  let branch := fun b =>
    lambdaBoundedTelescope b 1 fun hs body => do
      let #[h] := hs
        | failure
      let result ← responseHead (project body)
      guard (! result.containsFVar h.fvarId!)
      return result
  mkAppOptM ``ite #[none, some test, some inst, some (← branch yes), some (← branch no)]

/-- Read a choice inside the returned value, including an exhaustive enum request. -/
def responseChoices (value : Expr) : MetaM (Option (List String)) :=
  withHandler value fun xs body => do
    let_expr Reglur.Outcome.mk _ _ _ answer _ _ := ← whnf body
      | failure
    let choice ← responseHead answer
    if choice.isIte then
      let_expr ite _ _ _ yes no := choice
        | failure
      return [← responseLabel yes, ← responseLabel no]
    if let some matcher ← matchMatcherApp? choice then
      let #[subject] := matcher.discrs
        | failure
      let enum ← enumeration subject
      guard (!enum.ctors.isEmpty)
      return ← enum.ctors.mapM fun name => do responseLabel (← specialise matcher #[mkConst name])
    -- `cases` need not leave a matcher. Specialise the whole request so
    -- dependent eliminations also reduce, only when every input is covered.
    let some input := xs.back?
      | failure
    let .const type [] ← inferType input
      | failure
    let some info := getStructureInfo? (← getEnv) type
      | failure
    let #[field] := info.fieldNames
      | failure
    let enum ← enumeration (← mkProjection input field)
    guard (!enum.ctors.isEmpty)
    let ctor := mkConst (getStructureCtor (← getEnv) type).name
    enum.ctors.mapM fun name => do
      responseLabel (← whnf (answer.replaceFVar input (mkApp ctor (mkConst name))))

private def timeTerm (e : Expr) : MetaM Bool := do
  let some name := (← inferType e).constName?
    | return false
  return ["Time", "Moment", "Timestamp"].contains name.getString!

private partial def guardTerm (e : Expr) : ReadM String := do
  let env ← getEnv
  if let .fvar id := e then
    let decl ← id.getDecl
    if decl.userName == `as then
      let some role := decl.type.constName?
        | failure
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
    let some name := predicate.getAppFn.constName?
      | failure
    let args ← predicate.getAppArgs.mapM guardTerm
    let subject ←
      match args with
      | #[arg] | #["model", arg] => pure arg
      | _ => failure
    let adjective := words name
    if adjective.startsWith "valid " && (" " ++ subject).endsWith (adjective.drop 5).toString then
      return s!"Is the {subject} valid?"
    guard (! adjective.contains ' ')
    return s!"Is the {subject} {adjective}?"
  | bne _ inst a b =>
    guard (inst.isAppOf ``instBEqOfDecidableEq)
    if a.isAppOf ``HMod.hMod then
      let_expr HMod.hMod _ _ _ modInst x divisor := a
        | failure
      guard (modInst.isAppOf ``instHMod && modInst.appArg!.isConstOf ``Nat.instMod)
      guard ((← whnfD b).rawNatLit? == some 0)
      let amount ← requireSome (← whnfD divisor).rawNatLit?
      guard (amount > 0)
      return s!"Is the {← guardTerm x} a multiple of {amount}?"
    return s!"Is {← quantity b} the same as {← quantity a}?"
  | _ => failure

-- Reduce projections through prepared inputs without unfolding comparison operators.
private def reduceFields (e : Expr) : MetaM Expr :=
  transform e fun e => do
    if e.isAppOfArity ``id 2 then return .visit e.appArg!
    let some name := e.getAppFn.constName?
      | return .continue
    let some info ← getProjectionFnInfo? name
      | return .continue
    if info.fromClass then return .continue
    let some p ← unfoldDefinition? e
      | return .continue
    let some f ← reduceProj? p.getAppFn
      | return .continue
    return .visit (mkAppN f p.getAppArgs).headBeta

private def guardText (test : Expr) : MetaM (String × Bool) := do
  let test ← reduceFields test
  let cond ←
    match_expr (meta := false) test with
    | Eq _ cond truth => pure (if truth.isConstOf ``Bool.true then cond else test)
    | _ => pure test
  if let some question ← (positiveQuestion cond).run then return (question, true)
  if let some reading ← (guardReading cond).run then return (s!"Is {reading}?", false)
  return (s!"`{(← ppExpr cond).pretty}`", false)

private def lookupQuestion (env : Environment) (entity : Name) (lookup : Expr) : Option String := do
  let_expr List.find? _ predicate _ := lookup
    | none
  let .lam _ _ body _ := predicate
    | none
  let_expr BEq.beq _ instanceExpr key input := body
    | none
  guard (instanceExpr.isAppOf ``instBEqOfDecidableEq && input.isFVar)
  let field ← fieldOf env (mkBVar 0) key
  return s!"Is there a {words entity} with this {words field}?"

private def lookupBranches
    (matcher : MatcherApp) (subject type lookup : Expr) (continueWith : Expr → ReadM Json)
    : ReadM Json := do
  let some name := type.constName?
    | failure
  let absent ← mkAppOptM ``Option.none #[some type]
  let missing ← actionResponse (← specialise matcher #[absent])
  let question := lookupQuestion (← getEnv) name lookup
  let text ←
    match question with
    | some text => pure text
    | none => pure s!"`{(← ppExpr subject).pretty} = none`"
  let binder := Name.mkSimple name.getString!.decapitalize
  OptionT.mk <| withLocalDeclD binder type fun item =>
    OptionT.run do
      let found ← specialise matcher #[← mkAppM ``Option.some #[item]]
      return questionNode text question.isSome (answerNode missing) (← continueWith found)

private partial def earlyReturns
    (matcher : MatcherApp) (body : Expr) (continueWith : Expr → ReadM Json)
    : ReadM Json := do
  if body.isAppOf ``Option.none then
    return ← continueWith (← specialise matcher #[body])
  let_expr ite _ test _ result rest := body
    | failure
  let_expr Option.some _ _ := result
    | failure
  let (question, negative) ← guardText test
  let answer ← actionResponse (← specialise matcher #[result])
  let next ← earlyReturns matcher rest continueWith
  return questionNode question negative (answerNode answer) next

private partial def actionBranches (expression : Expr) : ReadM Json := do
  let body := expression.headBeta
  if body.isAppOf ``ite then
    let_expr ite _ test _ result rest := body
      | failure
    let (question, negative) ← guardText test
    let answer ← actionResponse result
    return questionNode question negative (answerNode answer) (← actionBranches rest)

  let some matcher ← matchMatcherApp? body
    | do
      let_expr Reglur.Outcome.mk _ _ _ answer _ _ := ← whnf body
        | return answerNode (← responseLabel body)
      actionBranches (← responseHead answer)
  let #[subject] := matcher.discrs
    | failure
  let_expr Option type := ← inferType subject
    | failure
  let definition ← reduceFields (← unfoldDefinition? subject).headBeta
  if definition.isAppOf ``ite || definition.isAppOf ``Option.none then
    earlyReturns matcher definition actionBranches
  else
    lookupBranches matcher subject type definition actionBranches

def actionOutcomes (value : Expr) : MetaM (Option Json) :=
  withHandler value fun _ body => actionBranches body

def actionActivity (value : Expr) : MetaM (Option Json) := do
  return (← actionOutcomes value).filter fun graph => !(graph.getObjValD "guard").isNull

end Reglur.Reading
