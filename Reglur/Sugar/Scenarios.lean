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
      select 1
      expect returned = vended noCoins
      expect announced = [sold 1]
      expect display.credit = 0

The attribute does two things. It runs the scenario against the rules there
and then, so a wrong expectation is an error on that definition. And it writes
the scenario down for `declare_rulebook` to gather.

Inside `expect`:

* `returned` and `announced` are what the latest action handed back and
  announced.
* An observer's name stands for what it sees right now: `display.credit`.

`expect a = b` shows both values when they differ, with `a` as what the rules
give and `b` as what was expected. Any other condition, such as `a ≤ b`, is
checked as it stands.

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

/-- The world a scenario is about, read from its type. -/
def scenarioWorld (scenario : Name) : MetaM Name := do
  let info ← getConstInfo scenario
  let (``Reglur.Scenario, #[world, _, _, _, result]) := (← whnfR info.type).getAppFnArgs
    | throwError "`@[scenario]` goes on a definition of type `Scenario Unit`"
  unless result.isConstOf ``Unit || result.isConstOf ``PUnit do
    throwError "`@[scenario]` goes on a definition of type `Scenario Unit`"
  let .const worldName _ := world
    | throwError "the world of the scenario `{scenario}` has no name"
  return worldName

/-- Run a scenario against the rules. Gives what is wrong, if anything. -/
def scenarioProblem? (scenario : Name) : MetaM (Option String) := do
  let world ← scenarioWorld scenario
  let some declared := (declaredExt.getState (← getEnv)).find? (·.world == world)
    | throwError "no actions are declared for `{world}`: `declare_actions` must come before \
        the scenarios"
  let problem ← mkAppM ``Reglur.Scenario.problem?
    #[mkConst scenario, mkConst declared.perform, mkConst declared.start]
  evalProblem problem

syntax (name := scenario) "scenario " str : attr

initialize registerBuiltinAttribute {
  name := `scenario
  descr := "a scenario with its title: checked against the rules here, and gathered by \
    `declare_rulebook`"
  applicationTime := .afterCompilation
  add := fun declaration stx kind => do
    unless kind == .global do
      throwError "`@[scenario]` cannot be local or scoped"
    let `(attr| scenario $title:str) := stx
      | throwError "`@[scenario]` needs a title: `@[scenario \"what this shows\"]`"
    if let some problem ← (scenarioProblem? declaration).run' then
      throwError "the rules do not meet the scenario \"{title.getString}\"\n{problem}"
    modifyEnv (scenarioExt.addEntry · (declaration, title.getString))
}

/-! ## `expect` -/

/-- Every name written in a piece of syntax. -/
partial def namesIn : Syntax → Array Name
  | .ident _ _ name _ => #[name.eraseMacroScopes]
  | .node _ _ parts => parts.flatMap namesIn
  | _ => #[]

/-- If a name written in an expectation begins with an observer, such as
`display` in `display.credit`, give that beginning and the observer. -/
def observerIn (written : Name) : TermElabM (Option (Name × Name)) := do
  for (constant, fields) in ← resolveGlobalName written do
    let beginning := fields.foldl (fun name _ => name.getPrefix) written
    if beginning.isAtomic then
      let type ← whnfR (← getConstInfo constant).type
      if type.isAppOfArity ``Reglur.Observer 2 then
        return some (beginning, constant)
  return none

syntax (name := expectCheck) "expect_check% " term : term

elab_rules : term <= expectedType
  | `(expect_check% $condition) => do
    let fileName := (System.FilePath.mk (← getFileName)).fileName.getD (← getFileName)
    let fileMap ← getFileMap
    let line := match condition.raw.getPos? with
      | some position => (fileMap.toPosition position).line
      | none => 0
    let source := (condition.raw.reprint.getD "").trimAscii
    let what := s!"{fileName}:{line}: expect {source}"

    let localNames := (← getLCtx).foldl (fun names declaration => names.push declaration.userName) #[]
    let written := (namesIn condition).filter fun name => !localNames.contains name.getRoot
    let needsLatest := written.any fun name => name.getRoot == `returned || name.getRoot == `announced
    let mut observers : Array (Name × Name) := #[]
    for name in written do
      if let some (beginning, constant) ← observerIn name then
        if !observers.any (·.1 == beginning) then
          observers := observers.push (beginning, constant)

    let progress := mkIdent `progress
    let wrap (verdict : Term) : TermElabM Term := do
      let mut body := verdict
      for (beginning, constant) in observers.reverse do
        body ← `(let $(mkIdent beginning):ident :=
          Reglur.Observer.sees $(mkCIdent constant) (Reglur.Scenario.Progress.world $progress)
          $body)
      if needsLatest then
        body ← `(match Reglur.Scenario.Progress.latest $progress with
          | none => some $(quote s!"{what}\n  nothing has been done yet")
          | some ($(mkIdent `returned), $(mkIdent `announced)) => $body)
      `(fun $progress => $body)
    let attempt (verdict : Term) : TermElabM Expr := do
      let check ← Term.elabTermEnsuringType (← wrap verdict) expectedType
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
    `(doElem| Reglur.Scenario.expecting (expect_check% $condition))

end Reglur.Sugar
