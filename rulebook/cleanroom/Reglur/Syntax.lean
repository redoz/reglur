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
syntax "let " term " := " term (" else " &"refuse" term)? : instruction
syntax atomic(ident " := ") term : instruction
syntax "announce " term (" if " term)? : instruction
syntax "hand " "back " term (" if " term)? : instruction
syntax "refuse " term (" if " term)? : instruction
syntax blockInput := "(" ident " : " term ")"
syntax blockAction := withPosition("action " ident blockInput*
  colGt withPosition((colGe instruction)+))
syntax blockNotice := withPosition("whenever " term ", " "announce " term)
syntax "rules " "for " ident " : " term ", " &"handing" "back " term ", " &"announcing" term
  blockNotice* blockAction+ "end " &"rules" : command

-- A suffix is a continuation. A refusal skips that continuation entirely.
private def compile (model prior notices : Ident) (steps : Array Syntax)
    (finish : Term) : CommandElabM Term := do
  let mut tail : Option Term := none
  let refused := fun (reason : Term) => `(Reglur.Outcome.mk (.refused $reason) [] $prior)
  for raw in steps.reverse do
    let line : TSyntax `instruction := ⟨raw⟩
    let next : CommandElabM Term := do
      let some result := tail | throwErrorAt raw "expected a final hand back or refuse"
      return result
    let stop : Term → Option Term → CommandElabM Term := fun result test => do
      if let some condition := test then do
        let rest ← next
        `(if $condition then $result else $rest)
      else
        if tail.isSome then throwErrorAt raw "unreachable instructions"
        pure result
    let result ← match line with
      | `(instruction| refuse $reason $[if $condition]?) =>
        stop (← refused reason) condition
      | `(instruction| hand back $value $[if $condition]?) => do
        let out ← `(Reglur.Outcome.mk $value ($notices ++ $finish) $model)
        stop out condition
      | `(instruction| announce $value $[if $condition]?) => do
        let added ← if let some test := condition then `(if $test then [$value] else []) else `([$value])
        `(let $notices := $notices ++ $added; $(← next))
      | `(instruction| let $pat := $value else refuse $reason) =>
        `(match ($value) with | $pat:term => $(← next) | _ => $(← refused reason))
      | `(instruction| let $pat := $value) => `(let $pat:term := $value; $(← next))
      | `(instruction| $lhs:ident := $value) => do
        unless lhs.getId.getPrefix == model.getId do throwErrorAt lhs "expected a model field"
        let field := mkIdent (.mkSimple lhs.getId.getString!)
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
    let notes := mkIdent (← MonadQuotation.addMacroScope `blockNotices)
    let mut finish ← `(([] : List $notice))
    for hook in hooks.reverse do
      let test : Term := ⟨hook.raw[1]⟩
      let value : Term := ⟨hook.raw[4]⟩
      finish ← `(if $test then $value :: $finish else $finish)
    let actionType := mkIdent `Action
    let mut ctors := #[]
    let mut alts := #[]
    for branch in actions do
      let name : Ident := ⟨branch.raw[1]⟩
      let inputs := branch.raw[2].getArgs
      let params ← inputs.mapM fun input => do
        let key : Ident := ⟨input[1]⟩
        let ty : Term := ⟨input[3]⟩
        `(bracketedBinder| ($key : $ty))
      ctors := ctors.push (← `(ctor| | $name:ident $params:bracketedBinder*))
      let args := inputs.map fun input => (⟨input[1]⟩ : Term)
      let body ← compile m prior notes branch.raw[3].getArgs finish
      elabCommand (← `(command| def $name:ident ($m : $model) $params:bracketedBinder* :
          Reglur.Outcome $model $response $notice :=
        let $prior := $m
        let $notes : List $notice := []
        $body))
      alts := alts.push (← `(matchAltExpr| | .$name:ident $args:term* => $name $m $args:term*))
    elabCommand (← `(command| inductive $actionType:ident where $ctors:ctor*
      deriving Repr, DecidableEq))
    elabCommand (← `(command| def $(mkIdent `perform):ident ($m : $model) (step : $actionType) :
        Reglur.Outcome $model $response $notice :=
      match step with $alts:matchAlt*))

end Blocks
end Reglur
