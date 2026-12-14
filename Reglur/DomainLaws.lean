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

/-- A new identity starts in the initial state. For a continuing identity,
unchanged state is allowed. Disappearance is a separate business decision. -/
def follows {Entity Key State : Type} [DecidableEq Key] [DecidableEq State]
    (life : Lifecycle State) (key : Entity → Key) (state : Entity → State)
    (before after : List Entity) : Bool :=
  after.all fun current =>
    match before.find? (fun old => decide (key old = key current)) with
    | none => decide (state current = life.initial)
    | some old => decide (state old = state current ∨ life.Allows (state old) (state current))

private def readView {View : Type} [FromJson View] (name : String)
    (views : List (String × Json)) : Except String View := do
  let some json := views.lookup name | throw s!"missing observation: {name}"
  fromJson? json

def snapshotLaw {Model View : Type} [FromJson View] (observer : Observer Model View)
    (title : String) (holds : View → Bool) : Law :=
  (s!"{observer.name}: {title}", fun seen => do
    return some (holds (← readView observer.name seen.after)))

def transitionLaw {Model View : Type} [FromJson View] (observer : Observer Model View)
    (title : String) (holds : View → View → Bool) : Law :=
  (s!"{observer.name}: {title}", fun seen => do
    let before ← readView observer.name seen.before
    return some (holds before (← readView observer.name seen.after)))

open Elab Term Meta

private def stepClaims (before after : Expr) (lifecycles : Array Ident) :
    TermElabM (Array (String × Expr)) := do
  let env ← getEnv
  let type ← whnf (← inferType after)
  unless ← isDefEq type (← inferType before) do throwError "the snapshots must have the same type"
  let some (.domain collections) := lookup env (type.getAppFn.constName?.getD .anonymous)
    | throwError "expected a snapshot tagged `@[domain]`"
  lifecycles.mapM fun id => do
    let name ← resolveGlobalConstNoOverload id
    let some (.lifecycle field) := lookup env name
      | throwErrorAt id "`{name}` must be tagged `@[lifecycle ...]`"
    let some collection := collections.find? (·.entity == field.getPrefix)
      | throwErrorAt id "the domain has no collection of `{field.getPrefix}`"
    let rows := Lean.mkConst collection.field
    let check ← mkAppM ``follows #[mkConst name, mkConst collection.key, mkConst field,
      mkApp rows before, mkApp rows after]
    let title := s!"{collection.entity.getString!}.{field.getString!} follows {name.getString!}"
    return (title, ← mkEq check (mkConst ``true))

/-- Lifecycle obligations only. Use `domain_valid%` for snapshot validity. -/
elab "domain_step% " before:term:max after:term:max " [" lives:ident,* "]" : term => do
  let first ← elabTermAndSynthesize before none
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
  withLocalDeclD `before view fun before => withLocalDeclD `after view fun after => do
    let mut laws := #[]
    for (title, claim) in ← snapshotClaims after relations do
      let check ← mkLambdaFVars #[after] (← mkDecide claim)
      laws := laws.push (← mkAppM ``snapshotLaw #[obs, toExpr title, check])
    for (title, claim) in ← stepClaims before after lives do
      let check ← mkLambdaFVars #[before, after] (← mkDecide claim)
      laws := laws.push (← mkAppM ``transitionLaw #[obs, toExpr title, check])
    mkListLit (mkConst ``Law) laws.toList

end Reglur.Domain
