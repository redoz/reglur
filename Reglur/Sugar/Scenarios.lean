import Lean
import Reglur.Scenario
import Reglur.Sugar.Registry

/-!
# `@[scenario "..."]` and `expect`

A scenario is an ordinary definition with a title:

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

/-- The model a scenario is about, read from its type. -/
def scenarioModel (scenario : Name) : MetaM Name := do
  let info ← getConstInfo scenario
  let (``Reglur.Scenario, #[model, _, _, _, result]) := (← whnfR info.type).getAppFnArgs
    | throwError "`@[scenario]` goes on a definition of type `Scenario Unit`"
  unless result.isConstOf ``Unit || result.isConstOf ``PUnit do
    throwError "`@[scenario]` goes on a definition of type `Scenario Unit`"
  let .const modelName _ := model
    | throwError "the model of the scenario `{scenario}` has no name"
  return modelName

/-- Run a scenario against the rules. Gives what is wrong, if anything. -/
def scenarioProblem? (scenario : Name) : MetaM (Option String) := do
  let model ← scenarioModel scenario
  let some declared := (declaredExt.getState (← getEnv)).find? (·.model == model)
    | throwError "no actions are declared for `{model}`: `declare_actions` must come before \
        the scenarios"
  let problem ←
    mkAppM ``Reglur.Scenario.problem?
      #[mkConst scenario, mkConst declared.perform, mkConst declared.start]
  evalProblem problem

syntax (name := scenario) "scenario " str : attr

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
      let `(attr| scenario $title:str) := stx
        | throwError "`@[scenario]` needs a title: `@[scenario \"what this shows\"]`"
      if recoveredBody (← getEnv) declaration then return
      if let some problem ← (scenarioProblem? declaration).run' then
        throwError "the rules do not meet the scenario \"{title.getString}\"\
          \n{problem}"
      assignAnnotation `scenario declaration
      modifyEnv (scenarioExt.addEntry · (declaration, title.getString))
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
