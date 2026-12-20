import Lean

/- Standalone reader of the action-block language. No Reglur imports. -/
namespace Reglur

structure Outcome (M R N : Type) where
  returned : R
  announced : List N
  model : M

namespace Blocks
open Lean Elab Command

declare_syntax_cat instruction
syntax "let " term " := " term (" else " instruction)? : instruction
syntax atomic(ident " := ") term : instruction
syntax "announce " term (" if " term)? : instruction
syntax "hand " &"back " term (" if " term)? : instruction
syntax "refuse " term (" if " term)? : instruction
syntax blockInput := "(" ident+ " : " term ")"
syntax (docComment)? "action " ident blockInput* many1Indent(instruction) : command
syntax (docComment)? "whenever " term ", " many1Indent(instruction) : command
syntax "rules " "for " ident " : " term ", " &"handing" &"back " term ", " &"announcing" term : command
syntax (docComment)? "end " "rules" : command

private def validateName (model : Ident) (pattern : Syntax) : CommandElabM Unit := do
  for node in pattern.topDown do
    if node.isIdent && [model.getId, `before].contains node.getId then
      throwErrorAt node "reserved model name"

private def noticeList (line : TSyntax `instruction) : CommandElabM Term := do
  match line with
  | `(instruction| announce $value $[if $condition]?) =>
    if let some test := condition then `(if $test then [$value] else []) else `([$value])
  | _ => throwErrorAt line "expected announce"

-- A suffix is a continuation. A refusal skips that continuation entirely.
private def compile (model prior notices : Ident) (steps : Array Syntax)
    (finish : Term) : CommandElabM Term := do
  let mut tail : Option Term := none
  let refused := fun (reason : Term) => `(Reglur.Outcome.mk (.refused $reason) [] $prior)
  let success := fun (value : Term) => `(Reglur.Outcome.mk $value ($notices ++ $finish) $model)
  for raw in steps, i in [:steps.size] do
    let line : TSyntax `instruction := ⟨raw⟩
    match line with
    | `(instruction| refuse $_) | `(instruction| hand back $_) =>
      if let some extra := steps[i+1]? then throwErrorAt extra "unreachable instruction"
    | `(instruction| let $pat := $_ $[else $alt]?) =>
      validateName model pat
      if let some ending := alt then
        match ending with
        | `(instruction| refuse $_) | `(instruction| hand back $_) => pure ()
        | _ => throwErrorAt ending "expected an unconditional hand back or refuse"
    | `(instruction| $lhs:ident := $_) =>
      unless model.getId.isPrefixOf lhs.getId do throwErrorAt lhs "expected a model field"
    | _ => pure ()
  for raw in steps.reverse do
    let line : TSyntax `instruction := ⟨raw⟩
    let next : CommandElabM Term := do
      let some result := tail | throwError "expected a final hand back or refuse"
      return result
    let stop : Term → Option Term → CommandElabM Term := fun result test => do
      if let some condition := test then do
        let rest ← next
        `(if $condition then $result else $rest)
      else
        pure result
    let result ← match line with
      | `(instruction| refuse $reason $[if $condition]?) =>
        stop (← refused reason) condition
      | `(instruction| hand back $value $[if $condition]?) => do
        stop (← success value) condition
      | `(instruction| announce $_ $[if $_]?) =>
        `(let $notices := $notices ++ $(← noticeList line); $(← next))
      | `(instruction| let $pat := $value else $alt) => do
        let fallback ← match alt with
          | `(instruction| refuse $reason) => refused reason
          | `(instruction| hand back $answer) => success answer
          | _ => throwErrorAt alt "expected an unconditional hand back or refuse"
        `(match ($value) with | $pat:term => $(← next) | _ => $fallback)
      | `(instruction| let $pat := $value) => `(let $pat:term := $value; $(← next))
      | `(instruction| $lhs:ident := $value) => do
        if lhs.getId == model.getId then
          `(let $model := $value; $(← next))
        else
          let field := mkIdentFrom lhs (lhs.getId.replacePrefix model.getId .anonymous)
          `(let $model := { $model with $field:ident := $value }; $(← next))
      | _ => throwErrorAt raw "unknown instruction"
    tail := some result
  let some result := tail | throwError "empty action"
  return result

open Lean.Parser.Command Lean.Parser.Term

structure Pending where
  header : Syntax
  owner : Name
  receiver : Ident
  model : Term
  response : Term
  notice : Term
  cases : Array Ident
  finish : Term
  ctors : Array (TSyntax ``ctor) := #[]
  alts : Array (TSyntax ``matchAlt) := #[]

initialize pending : EnvExtension (Option Pending) ← registerEnvExtension (pure none)

private def currentBlock : CommandElabM Pending := do
  let some block := pending.getState (← getEnv) |
    throwError "expected a command between `rules for` and `end rules`"
  unless block.owner == (← getCurrNamespace) do
    throwError "return to the opening namespace of `rules for`"
  return block

@[command_elab Lean.Parser.Command.eoi] def finishFile : CommandElab := fun _ => do
  let env ← getEnv
  if (env.getModuleIdxFor? ``pending).isSome then
    if let some block := pending.getState env then
      throwErrorAt block.header "missing `end rules`"
  throwUnsupportedSyntax

elab_rules : command
  | `(command| rules for $m:ident : $model, handing back $response, announcing $notice) => do
    if (pending.getState (← getEnv)).isSome then throwError "previous rules are still open"
    if m.getId == `before then throwErrorAt m "before names the entry model"
    let mut cases := #[]
    for t in [response, notice] do
      if t.raw.isIdent then
        let ns ← liftCoreM (realizeGlobalConstNoOverloadWithInfo t)
        cases := cases.push (mkIdent (`_root_ ++ ns))
        if t == response then
          if let some ctor := (← getEnv).find? (ns ++ `refused) then
            if let .forallE _ arg _ _ := ctor.type then
              if let some reason := arg.getAppFn.constName? then
                cases := cases.push (mkIdent (`_root_ ++ reason))
    let block : Pending := {
      header := ← getRef
      owner := ← getCurrNamespace
      receiver := m
      model, response, notice, cases
      finish := ← `(([] : List $notice)) }
    modifyEnv (pending.setState · (some block))
  | `(command| $[$_:docComment]? whenever $test, $steps:instruction*) => do
    let block ← currentBlock
    unless block.ctors.isEmpty do throwError "`whenever` must go before the actions"
    let mut batch ← `(([] : List $(block.notice)))
    for step in steps do
      batch ← `($batch ++ $(← noticeList step))
    let finish ← `($(block.finish) ++ (if $test then $batch else []))
    modifyEnv (pending.setState · (some {block with finish}))
  | `(command| $[$doc:docComment]? action $name:ident $inputs:blockInput* $steps:instruction*) => do
    let block ← currentBlock
    let m := block.receiver
    let prior := mkIdent `before
    let notes := mkIdent (← MonadQuotation.addMacroScope `blockNotices)
    let complete := mkIdent (← MonadQuotation.addMacroScope `complete)
    let mut params := #[]
    let mut args : Array Ident := #[]
    for input in inputs do
      let `(blockInput| ($keys* : $ty)) := input | throwUnsupportedSyntax
      for key in keys do
        validateName m key
        if args.any (·.getId == key.getId) then throwErrorAt key "repeated action input"
        params := params.push (← `(bracketedBinder| ($key : $ty)))
        args := args.push key
    let body ← compile m prior notes (steps.map (·.raw)) (← `($complete $prior $m))
    let mut value ← `(let $prior := $m; let $notes : List $(block.notice) := []; $body)
    let mut type ← `(Reglur.Outcome $(block.model) $(block.response) $(block.notice))
    if !params.isEmpty then
      type ← `(∀ $params:bracketedBinder*, $type)
      value ← `(fun $args:ident* => $value)
    let definition ← `(command| set_option autoImplicit false in
      $[$doc:docComment]? def $name:ident ($m : $(block.model)) : $type :=
        let $complete := fun ($prior $m : $(block.model)) => $(block.finish)
        $value)
    if block.cases.isEmpty then elabCommand definition
    else elabCommand (← `(command| open $[$(block.cases)]* in $definition:command))
    let fn := mkCIdent (block.owner ++ name.getId)
    let ctors := block.ctors.push (← `(ctor| | $name:ident $params:bracketedBinder*))
    let alts := block.alts.push (← `(matchAltExpr| | .$name:ident $args:ident* => $fn $m $args:ident*))
    modifyEnv (pending.setState · (some {block with ctors, alts}))
  | `(command| $[$doc:docComment]? end rules) => do
    let block ← currentBlock
    if block.ctors.isEmpty then throwError "there are no actions in these rules"
    modifyEnv (pending.setState · none)
    let m := block.receiver
    let actionType := mkIdent `Action
    elabCommand (← `(command| set_option autoImplicit false in
      $[$doc:docComment]? inductive $actionType:ident where $(block.ctors):ctor*
      deriving Repr, DecidableEq, Inhabited))
    elabCommand (← `(command| def $(mkIdent `perform):ident ($m : $(block.model)) (step : $actionType) :
        Reglur.Outcome $(block.model) $(block.response) $(block.notice) :=
      match step with $(block.alts):matchAlt*))

end Blocks
end Reglur
