import Reglur.Reading.Rules
import Reglur.Reading.Activities
import Reglur.Reading.Decisions

/-!
Controlled English for the reading edition. Recognise whole expressions, not
fragments of pretty-printed text. An unsupported obligation cancels the reading.
-/

namespace Reglur.Reading

open Lean Meta

private def withResponseTable (env : Environment) (request : Expr) (clause : Clause)
    : MetaM Clause := do
  let some meaning := clause.meaning
    | return clause
  let some rows ← (Recognize.responseTable env request meaning).run
    | return clause
  return { clause with meaning := some { meaning with responseTable := rows } }

private def translate (kind : String) (value : Expr) : MetaM (Option Clauses) := do
  let env ← getEnv
  lambdaTelescope value fun args body => do
    match kind, args with
    | "invariant", #[book] => return Recognize.invariant env book body
    | "transition", #[before, after] => return Recognize.transition env before after body
    | "rule", #[request, effect] =>
      match Recognize.rule env request effect body with
      | some clauses => return some (← clauses.mapM (withResponseTable env request))
      | none => (Recognize.decisionTable env request effect body).run
    | _, _ => return none

private def concise (clause : Clause) : Bool :=
  let sentences := clause.requirements ++ clause.groups.flatMap (·.lines)
  sentences.all fun sentence =>
    let words := (sentence.splitOn " ").filter (!·.isEmpty)
    words.length ≤ 25

def describe (kind : String) (value : Expr) : MetaM (Option Clauses) := do
  return (← translate kind value).filter (·.all concise)

end Reglur.Reading
