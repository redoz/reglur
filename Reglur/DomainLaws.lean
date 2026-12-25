import Reglur.Lifecycle
import Reglur.Observer
import Reglur.Seen

/-!
# Holding an observed domain to its declarations

`domain_laws% shop [contents, fulfilment]` checks keys and the selected
relationships after each step. A lifecycle compares the two snapshots by
identity. Choose it only when each change is observable.
-/

namespace Reglur.Domain

open Lean

/--
A new identity starts in the initial state. For a continuing identity,
unchanged state is allowed. Disappearance is a separate business decision.
-/
def follows
    {Entity Key State : Type} [DecidableEq Key] [DecidableEq State]
    (life : Lifecycle State) (key : Entity → Key) (state : Entity → State)
    (before after : List Entity)
    : Bool :=
  after.all fun current =>
    let matchesKey := fun old => decide (key old = key current)
    if before.any matchesKey then
      before.all fun old =>
        ! matchesKey old
          || decide (state old = state current ∨ life.Allows (state old) (state current))
    else
      decide (state current = life.initial)

def snapshotLaw
    {Model View : Type} [FromJson View]
    (observer : Observer Model View) (title : String) (holds : View → Bool)
    : Law :=
  (Law.ofCheck s!"{observer.name}: {title}" fun seen => do
    return some (holds (← observer.readView seen.after)))

def transitionLaw
    {Model View : Type} [FromJson View]
    (observer : Observer Model View) (title : String) (holds : View → View → Bool)
    : Law :=
  (Law.ofCheck s!"{observer.name}: {title}" fun seen => do
    let before ← observer.readView seen.before
    return some (holds before (← observer.readView seen.after)))

open Elab Term Meta

private def stepClaims (before after : Expr) (lifecycles : Array Ident)
    : TermElabM (Array Claim) := do
  let env ← getEnv
  let type ← whnf (← inferType after)
  unless ← isDefEq type (← inferType before) do
    throwError "the snapshots must have the same type"
  let some (.domain collections) := lookup env (type.getAppFn.constName?.getD .anonymous)
    | throwError "expected a snapshot tagged `@[domain]`"
  lifecycles.mapM fun id => do
    let name ← resolveGlobalConstNoOverload id
    let some (.lifecycle field) := lookup env name
      | throwErrorAt id "`{name}` must be tagged `@[lifecycle ...]`"
    let some collection := collections.find? (·.entity == field.getPrefix)
      | throwErrorAt id "the domain has no collection of `{field.getPrefix}`"
    let rows := Lean.mkConst collection.field
    let check ←
      mkAppM ``follows #[
        mkConst name, mkConst collection.key, mkConst field,
        mkApp rows before, mkApp rows after
      ]
    let title := s!"{collection.entity.getString!}.{field.getString!} follows {name.getString!}"
    return { declaration := name, title, proposition := ← mkEq check (mkConst ``true) }

/-- Lifecycle obligations only. Use `domain_valid%` for snapshot validity. -/
elab "domain_step% " before:term:max after:term:max " [" lives:ident,* "]" : term => do
  let first ← elabTermAndSynthesize before none
  tryPostponeIfMVar (← whnf (← inferType first))
  let second ← elabTermAndSynthesize after (some (← inferType first))
  return conjunction (← stepClaims first second lives.getElems)

elab "domain_laws% " observer:term:max " [" selected:ident,* "]" : term => do
  let obs ← elabTermAndSynthesize observer none
  let (``Observer, #[_, view]) := (← whnf (← inferType obs)).getAppFnArgs
    | throwErrorAt observer "expected a Reglur.Observer of a domain snapshot"
  let mut relations := #[]
  let mut lives := #[]
  for id in selected.getElems do
    let name ← resolveGlobalConstNoOverload id
    match lookup (← getEnv) name with
    | some (.relationship ..) => relations := relations.push id
    | some (.lifecycle ..) => lives := lives.push id
    | _ => throwErrorAt id "`{name}` must be a relationship or lifecycle"
  withLocalDeclD `before view fun before =>
    withLocalDeclD `after view fun after => do
      let mut laws := #[]
      let derive := fun (adapter : Name) (args : Array Expr) (claim : Claim) => do
        let check ← mkLambdaFVars args (← mkDecide claim.proposition)
        let law ← mkAppM adapter #[obs, toExpr claim.title, check]
        let some name := obs.getAppFn.constName?
          | return law
        mkAppM ``Law.forDomain #[
          toExpr name, toExpr claim.declaration, toExpr claim.perSource,
          toExpr (adapter == ``transitionLaw), law
        ]
      for claim in ← snapshotClaims after relations do
        laws := laws.push (← derive ``snapshotLaw #[after] claim)
      for claim in ← stepClaims before after lives do
        laws := laws.push (← derive ``transitionLaw #[before, after] claim)
      mkListLit (mkConst ``Law) laws.toList

end Reglur.Domain
