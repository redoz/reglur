import Reglur.DomainLaws

/-!
# Stating laws about what can be seen

An invariant takes one view. A transition takes the same view before and
after a step. Both definitions are ordinary propositions. Only selecting
them for execution with `laws_for%` requires a decision procedure.
-/

namespace Reglur.Sugar

open Lean Elab Term Meta

inductive LawKind where
  | invariant
  | transition
deriving Inhabited, BEq

structure TaggedLaw where
  title : String
  kind : LawKind
deriving Inhabited

initialize lawExt : SimplePersistentEnvExtension (Name × TaggedLaw) (NameMap TaggedLaw) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun entries (name, law) => entries.insert name law
    addImportedFn := fun imports => imports.foldl (fun entries group =>
      group.foldl (fun acc (name, law) => acc.insert name law) entries) {}
  }

syntax (name := invariant) &"invariant" str : attr
syntax (name := transition) &"transition" str : attr

private def registerLaw (kind : LawKind) (name : Name) (title : String)
    (scope : AttributeKind) : CoreM Unit := do
  unless scope == .global do throwError "law annotations cannot be local or scoped"
  if title.trimAscii.isEmpty then throwError "a law needs a title"
  if (lawExt.getState (← getEnv)).contains name then
    throwError "`{name}` is already tagged as a law"
  let .defnInfo info ← getConstInfo name | throwError "a law must be a definition"
  unless info.levelParams.isEmpty do throwError "a law needs a fixed view type"
  match kind, info.type with
  | .invariant, .forallE _ _ (.sort .zero) .default => pure ()
  | .transition, .forallE _ before (.forallE _ after (.sort .zero) .default) .default =>
    if after.hasLooseBVars || !(← (isDefEq before after).run') then
      throwError "a transition must take the same view type before and after"
  | .invariant, _ => throwError "an invariant must take one view and return Prop"
  | .transition, _ => throwError "a transition must take two views and return Prop"
  modifyEnv (lawExt.addEntry · (name, { title, kind }))

initialize registerBuiltinAttribute {
  name := `invariant
  descr := "a law about a single observation"
  applicationTime := .afterCompilation
  add := fun name stx scope => do
    let `(attr| invariant $title:str) := stx | throwError "expected an invariant title"
    registerLaw .invariant name title.getString scope
}

initialize registerBuiltinAttribute {
  name := `transition
  descr := "a law relating the observations before and after a step"
  applicationTime := .afterCompilation
  add := fun name stx scope => do
    let `(attr| transition $title:str) := stx | throwError "expected a transition title"
    registerLaw .transition name title.getString scope
}

elab "laws_for% " observer:term:max " [" ids:ident,+ "]" : term => do
  let obs ← elabTermAndSynthesize observer none
  let (``Observer, #[_, view]) := (← whnf (← inferType obs)).getAppFnArgs
    | throwErrorAt observer "expected a Reglur.Observer"
  let mut checks := #[]
  let mut names := #[]
  for id in ids.getElems do
    let name ← resolveGlobalConstNoOverload id
    let some law := (lawExt.getState (← getEnv)).find? name
      | throwErrorAt id "`{name}` must be tagged `@[invariant ...]` or `@[transition ...]`"
    if names.contains name then throwErrorAt id "`{name}` is already selected"
    names := names.push name
    let info ← getConstInfo name
    unless ← isDefEq info.type.bindingDomain! view do
      throwErrorAt id "`{name}` expects `{info.type.bindingDomain!}`, but the observer shows `{view}`"
    let check ← forallTelescope info.type fun args _ => do
      let prop := mkAppN (Lean.mkConst name) args
      let some body ← unfoldDefinition? prop | throwErrorAt id "cannot unfold `{name}`"
      mkLambdaFVars args (← withRef id <| mkDecide body)
    let adapter := match law.kind with
      | .invariant => ``Domain.snapshotLaw
      | .transition => ``Domain.transitionLaw
    let executable ← mkAppM adapter #[obs, toExpr law.title, check]
    checks := checks.push (← mkAppM ``Law.fromDeclaration #[toExpr name, executable])
  mkListLit (mkConst ``Law) checks.toList

end Reglur.Sugar
