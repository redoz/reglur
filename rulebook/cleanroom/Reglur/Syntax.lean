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
syntax "hand " "back " term (" if " term)? : instruction
syntax "refuse " term (" if " term)? : instruction
syntax blockInput := "(" ident+ " : " term ")"
syntax blockAction := withPosition("action " ident blockInput*
  colGt withPosition((colGe instruction)+))
syntax blockNotice := withPosition("whenever " term ", " many1Indent(instruction))
syntax "rules " "for " ident " : " term ", " &"handing" "back " term ", " &"announcing" term
  blockNotice* blockAction+ "end " &"rules" : command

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

open Lean.Parser.Command Lean.Parser.Term in
elab_rules : command
  | `(command| rules for $m:ident : $model, handing back $response, announcing $notice
        $hooks:blockNotice* $actions:blockAction* end rules) => do
    let prior := mkIdent `before
    if m.getId == prior.getId then throwErrorAt m "before names the entry model"
    let notes := mkIdent (← MonadQuotation.addMacroScope `blockNotices)
    let complete := mkIdent (← MonadQuotation.addMacroScope `complete)
    let mut finish ← `(([] : List $notice))
    for hook in hooks.reverse do
      let test : Term := ⟨hook.raw[1]⟩
      let mut batch ← `(([] : List $notice))
      for raw in hook.raw[3].getArgs.reverse do
        batch ← `($(← noticeList ⟨raw⟩) ++ $batch)
      finish ← `((if $test then $batch else []) ++ $finish)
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
    let actionType := mkIdent `Action
    let mut ctors := #[]
    let mut alts := #[]
    for branch in actions do
      let name : Ident := ⟨branch.raw[1]⟩
      let mut params := #[]
      let mut args : Array Ident := #[]
      for input in branch.raw[2].getArgs do
        let ty : Term := ⟨input[3]⟩
        for raw in input[1].getArgs do
          let key : Ident := ⟨raw⟩
          validateName m raw
          if args.any (·.getId == key.getId) then throwErrorAt key "repeated action input"
          params := params.push (← `(bracketedBinder| ($key : $ty)))
          args := args.push key
      ctors := ctors.push (← `(ctor| | $name:ident $params:bracketedBinder*))
      let body ← withRef branch <| compile m prior notes branch.raw[3].getArgs (← `($complete $prior $m))
      let mut value ← `(let $prior := $m; let $notes : List $notice := []; $body)
      let mut type ← `(Reglur.Outcome $model $response $notice)
      if !params.isEmpty then
        type ← `(∀ $params:bracketedBinder*, $type)
        value ← `(fun $args:ident* => $value)
      let definition ← `(command| def $name:ident ($m : $model) : $type :=
        let $complete := fun ($prior $m : $model) => $finish
        $value)
      withRef branch do
        if cases.isEmpty then elabCommand definition
        else elabCommand (← `(command| open $[$cases]* in $definition:command))
      let fn := mkCIdent ((← getCurrNamespace) ++ name.getId)
      alts := alts.push (← `(matchAltExpr| | .$name:ident $args:ident* => $fn $m $args:ident*))
    elabCommand (← `(command| inductive $actionType:ident where $ctors:ctor*
      deriving Repr, DecidableEq, Inhabited))
    elabCommand (← `(command| def $(mkIdent `perform):ident ($m : $model) (step : $actionType) :
        Reglur.Outcome $model $response $notice :=
      match step with $alts:matchAlt*))

end Blocks
end Reglur
