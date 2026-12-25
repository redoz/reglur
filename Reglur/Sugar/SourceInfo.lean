import Lean

namespace Reglur.Sugar
open Lean Elab Command Meta

/-- Positions in the compiler's file map, before the declaration is excerpted. -/
structure SourceTerm where
  range : Syntax.Range
  declaration : Option Name
  type : String
  typeName : Option Name
deriving Inhabited

/-- A collection or optional field can still refer to a type declared by the author. -/
def previewType? : Expr → Option Name
  | .app (.const name _) item =>
    if [``Option, ``List, ``Array].contains name then previewType? item else some name
  | type => type.getAppFn.constName?

initialize sourceTerms : MapDeclarationExtension (Array SourceTerm) ← mkMapDeclarationExtension

-- Use the same context and metavariable assignments as Lean's editor hover.
-- Do not keep environments, syntax trees or local contexts in the module.
private def sourceTerm? (ctx : ContextInfo) (info : Info) : IO (Option SourceTerm) := do
  let decl ←
    match info with
    | .ofTermInfo term => pure term.expr.getAppFn.constName?
    | .ofFieldInfo field => pure (some field.projName)
    | _ => return none
  let some range := info.range?
    | return none
  unless range.start < range.stop do
    return none
  try
    ctx.runMetaM info.lctx do
      let some type ← info.type?
        | return none
      let type ← instantiateMVars type
      if type.hasExprMVar then return none
      return some ⟨range, decl, (← ppExpr type).pretty, previewType? type⟩
  catch _ =>
    return none

-- The .ilean index excludes locals. Lean's post-command pass sees the complete
-- tree, including asynchronous proofs, without replacing declaration elaborators.
private abbrev Index := NameMap (Array SourceTerm)

private initialize termIndex : StatefulLinter Index Unit ←
  registerStatefulLinter {}
    (post := fun _ previous _ _ _ => do
      let trees ← getInfoTrees
      liftM (m := IO) <| StateT.run' (s := previous) do
        for tree in trees do
          tree.visitM'
            (postNode := fun ci info _ => do
              let some name := ci.parentDecl?
                | return
              if let some term ← sourceTerm? ci info then
                modify fun m => m.insert name ((m.getD name #[]).push term))
        get)

/-- Snapshot the index for a book in this file, or for later imports. -/
def saveSourceTerms : CommandElabM Unit := do
  let some previous := (← get).prevLinterStates
    | return
  let index := termIndex.prevState previous.get
  modifyEnv fun env =>
    index.foldl (init := env) fun env n terms =>
      if env.contains n && (env.getModuleIdxFor? n).isNone && ! sourceTerms.contains env n then
        sourceTerms.insert env n terms
      else
        env

@[command_elab Lean.Parser.Command.eoi]
def finishSourceIndex : CommandElab := fun _ => saveSourceTerms

end Reglur.Sugar
