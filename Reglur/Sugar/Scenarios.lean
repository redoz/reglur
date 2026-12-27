import Lean
import Reglur.Scenario
import Reglur.Sugar.Registry
import Reglur.Requirements
import Reglur.UseCase

/-!
# `@[scenario "..."]` and `expect`

`@[scenario]` checks a `Scenario.Example` with `title`, `illustrates` and
`steps` fields. A title on the attribute lets the definition just give the steps:

    @[scenario "paying the exact price gives no change"]
    def exactPrice : Scenario Unit := do
      restock (slot := 1) (count := 2)
      times 6 (insert dime)
      let result ← select 1
      expect result = vended noCoins
      expect (← announced) = [sold 1]
      expect (← see display).credit = 0

The attribute does two things. It runs the scenario against the rules there
and then, so a wrong expectation is an error on that definition. And it writes
the scenario down for `declare_rulebook` to gather.

`expect` checks a condition and stops the scenario when it does not hold. It
brings nothing into reach: every name in the condition is one the scenario
already has. `(← announced)` is what the latest action announced, and
`(← see display)` is what that observer sees right now; both are ordinary
actions, read with Lean's ordinary `←`.

What `expect` adds is the report. A failure names the line and shows the
condition as it was written. `expect a = b` also shows both values, with `a`
as what the rules give and `b` as what was expected. Any other condition,
such as `a ≤ b`, is checked as it stands.

Without the sugar the last line reads
`expectEqual (← see display).credit 0`; see `Scenario.lean`.
-/

namespace Reglur.Sugar

open Lean Elab Meta

/-! ## `@[scenario "..."]` -/

unsafe def evalProblemUnsafe (problem : Expr) : MetaM (Option String) :=
  evalExpr (Option String) (mkApp (mkConst ``Option [Level.zero]) (mkConst ``String)) problem

/-- Run an expression of type `Option String` and give its value. -/
@[implemented_by evalProblemUnsafe]
opaque evalProblem (problem : Expr) : MetaM (Option String)

def checkIllustration (target : Name) : CoreM Unit := do
  unless requirement (← getEnv) target
      || (← MetaM.run' (whnfR (← getConstInfo target).type)).isConstOf ``UseCase do
    throwError "expected a rule, law or use case, got `{target}`"

private def checkScenario (name : Name) (title : Option String) : MetaM TaggedScenario := do
  let value := mkConst name
  let (title, targets, steps) ←
    match title with
    | some title => pure (title, none, value)
    | none => do
      unless (← whnfR (← getConstInfo name).type).isAppOf ``Scenario.Example do
        throwError "use `@[scenario]` on a `Scenario.Example` or give `Scenario Unit` a title"
      let .lit (.strVal title) ← whnf (← mkAppM ``Scenario.Example.title #[value])
        | throwError "expected a scenario title"
      let names : List Name ← reduceEval (← mkAppM ``Scenario.Example.illustrates #[value])
      for target in names do
        checkIllustration target
      pure (title, some names.toArray, ← mkAppM ``Scenario.Example.steps #[value])
  let (``Reglur.Scenario, #[model, _, _, _, result]) := (← whnfR (← inferType steps)).getAppFnArgs
    | throwError "`@[scenario]` goes on a definition of type `Scenario Unit`"
  unless result.isConstOf ``Unit || result.isConstOf ``PUnit do
    throwError "`@[scenario]` goes on a definition of type `Scenario Unit`"
  let .const model _ := model
    | throwError "the model of the scenario `{name}` has no name"
  let some declared := (declaredExt.getState (← getEnv)).find? (·.model == model)
    | throwError "no actions are declared for `{model}`: `declare_actions` must come before \
        the scenarios"
  let problem ←
    mkAppM ``Reglur.Scenario.problem? #[steps, mkConst declared.perform, mkConst declared.start]
  if let some message ← evalProblem problem then
    throwError "the rules do not meet the scenario \"{title}\"\
      \n{message}"
  return ⟨name, model, title, targets⟩

syntax (name := scenario) "scenario" (ppSpace str)? : attr

/--
Lean may apply attributes even after recovering from an error in a helper.
Only follow definitions in this module: imported modules have already compiled.
-/
private def recoveredBody (env : Environment) (scenario : Name) : Bool := Id.run do
  let mut pending := [scenario]
  let mut seen : NameSet := {}
  while let name :: rest := pending do
    pending := rest
    if seen.contains name || (env.getModuleIdxFor? name).isSome then continue
    seen := seen.insert name
    let some body := (env.find? name).bind (·.value? true)
      | continue
    if body.hasSyntheticSorry then return true
    pending := body.getUsedConstants.toList ++ pending
  return false

initialize
  registerBuiltinAttribute {
    name := `scenario
    descr :=
      "a scenario with its title: checked against the rules here, and gathered by \
        `declare_rulebook`"
    applicationTime := .afterCompilation
    add := fun declaration stx kind => do
      unless kind == .global do
        throwError "`@[scenario]` cannot be local or scoped"
      let `(attr| scenario $[$title:str]?) := stx
        | throwUnsupportedSyntax
      if recoveredBody (← getEnv) declaration then return
      let entry ← (checkScenario declaration (title.map (·.getString))).run'
      assignAnnotation `scenario declaration
      modifyEnv (scenarioExt.addEntry · entry)
  }

/-! ## `expect` -/

syntax (name := expectCheck) "expect_check% " str term : term

/--
The answer to an expectation, as an `Option String`: nothing when it
holds, or the line it was written on with what is wrong.
-/
elab_rules : term <= expectedType
  | `(expect_check% $source $condition) => do
    let fileName := (System.FilePath.mk (← getFileName)).fileName.getD (← getFileName)
    let fileMap ← getFileMap
    let line :=
      match condition.raw.getPos? <|> (← getRef).getPos? with
      | some position => (fileMap.toPosition position).line
      | none => 0
    let what := s!"{fileName}:{line}: expect {source.getString}"
    let attempt (verdict : Term) : TermElabM Expr := do
      let check ← Term.elabTermEnsuringType verdict expectedType
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars check
    let plain ← `(Reglur.Scenario.check $(quote what) (decide ($condition)))
    match condition with
    | `($actual = $expected) =>
      let saved ← saveState
      try
        Term.withoutErrToSorry <|
          attempt (← `(Reglur.Scenario.checkEqual $(quote what) ($actual) ($expected)))
      catch _ =>
        saved.restore
        attempt plain
    | _ => attempt plain

syntax (name := expectStep) "expect " term : doElem

macro_rules
  | `(doElem| expect $condition) =>
    let source := (condition.raw.reprint.getD "").trimAscii.toString
    `(doElem| Reglur.Scenario.verify (expect_check% $(quote source) $condition))

end Reglur.Sugar
