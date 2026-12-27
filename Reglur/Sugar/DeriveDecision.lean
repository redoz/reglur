import Reglur.Decision

namespace Reglur.Sugar

open Lean Meta Elab Tactic

private def fromAnswers
    {I A : Type} {rules : Rules I A} (solve : ∀ i, {a // ∀ b, rules.permits i b = true ↔ b = a})
    : Decision rules :=
  ⟨fun i => (solve i).val, fun i => (solve i).property⟩

private theorem inactive {p q : Prop} (h : ¬p) : (p → q) ↔ True :=
  iff_true_intro fun hp => absurd hp h

private theorem isolate (x a b : Nat) (h : a ≤ b) : x + a = b ↔ x = b - a := by omega

private partial def nextGuard (p : Expr) : Option Expr :=
  match p.getAppFnArgs with
  | (``And, #[l, r]) => nextGuard l <|> nextGuard r
  | _ => if p.isArrow then some p.bindingDomain! else none

/--
Substitute only variables introduced for the candidate. A whole-answer
equation needs no destructuring; open a record only to solve its fields.
When no candidate variables remain, reflexivity assigns the answer hole.
-/
private partial def inferAnswer (outer : LocalContext) : TacticM Unit :=
  withMainContext do
    let some (_, lhs, _) := (← getMainTarget).eq?
      | throwError "expected an answer equality"
    let some x := lhs.find? (fun e => e.isFVar && ! outer.contains e.fvarId!)
      | return ← evalTactic (← `(tactic| rfl))
    let goal ← getMainGoal
    if let some next ← substVar? goal x.fvarId! then
      replaceMainGoal [next]
    else
      let type ← whnf (← inferType x)
      unless isStructure (← getEnv) (type.getAppFn.constName?.getD .anonymous) do
        let field := (← x.fvarId!.getUserName).eraseMacroScopes
        throwError
          "could not determine `{field}` from the active constraints{indentD (← ppGoal goal)}"
      let #[next] ← goal.cases x.fvarId!
        | throwError "cannot decompose `{x}`"
      replaceMainGoal [next.mvarId]
      -- Reduce projections inside the Decidable instances of `if` expressions too.
      evalTactic (← `(tactic| try dsimp +instances only at *))
    inferAnswer outer

private partial def solveBranch (rules : Ident) : TacticM Unit :=
  withMainContext do
    let outer ← getLCtx
    let saved ← saveState
    evalTactic
      (← `(tactic| (
        refine ⟨?_, ?_⟩
        rotate_left
        intro candidate
        simp (disch := first | assumption | grind only) only [
          $rules:ident, Rules.permits, List.all_cons, List.all_nil, Bool.and_true,
          Bool.and_eq_true, decide_eq_true_eq, ne_eq, imp_iff_right, inactive, true_and, and_true, isolate])))
    let some (constraints, _) := (← getMainTarget).iff?
      | throwError "expected an equivalence"
    if let some guard := nextGuard constraints then
      if (guard.find? fun e => e.isFVar && ! outer.contains e.fvarId!).isSome then
        withMainContext do throwError "a guard depends on the candidate: {guard}"
      -- Split before choosing the answer. For an enumeration, splitting on the
      -- value itself avoids an impossible branch where no constructor matched.
      saved.restore
      if let some (.const type _, lhs, rhs) := guard.eq? then
        if (← isEnumType type) && (← isConstructorApp rhs <||> isConstructorApp lhs) then
          let term ← Term.exprToSyntax (if ← isConstructorApp rhs then lhs else rhs)
          evalTactic (← `(tactic| cases h : $term))
          for _ in ← getGoals do
            focusAndDone (solveBranch rules)
          return
      let dec ← synthInstance (mkApp (mkConst ``Decidable) guard)
      let (yes, no) ← (← getMainGoal).byCasesDec guard dec
      replaceMainGoal [yes.mvarId, no.mvarId]
      focusAndDone (solveBranch rules)
      focusAndDone (solveBranch rules)
    else
      evalTactic (← `(tactic| constructor))
      focusAndDone do
        evalTactic (← `(tactic| ((try simp only [and_imp]); intros)))
        inferAnswer outer
      -- Check the witness against every constraint, including redundant equations.
      pruneSolvedGoals
      evalTactic
        (← `(tactic| (intro eq; subst eq; repeat' first | apply And.intro | rfl | trivial)))
      if let g :: _ ← getUnsolvedGoals then
        throwError
          "could not prove that the inferred answer satisfies every rule{indentD (← ppGoal g)}"

/--
Derive an executable `Decision` from a named `rules_for%` selection.
Split decidable input guards, then solve conjunctions of equations for
the answer or its fields. A failed derivation leaves consistency open.
-/
elab "derive_decision" : tactic =>
  withoutRecover do
    let (``Decision, #[_, _, .const rules _]) := (← getMainTarget).getAppFnArgs
      | throwError "expected `Reglur.Decision` applied to a named selection of rules"
    try
      focusAndDone do
        evalTactic (← `(tactic| (apply fromAnswers; intro input)))
        solveBranch (mkCIdent rules)
    catch e =>
      if let .internal .. := e then throw e
      throwError "could not derive a decision for `{rules}`: {e.toMessageData}"

end Reglur.Sugar
