import Lean

/- A standalone reader for sequential scenarios over function actions. -/
namespace Reglur

structure Outcome (M R N : Type) where
  returned : R
  announced : List N
  model : M

structure Observer (M V : Type) where
  name : String
  sees : M → V

structure Recording (M R N : Type) where
  model : M
  last : Option (Outcome M R N) := none
  thorough : Bool := true
  steps : Array (String × Bool) := #[]

abbrev Scenario (M R N X : Type) := StateT (Recording M R N) (Except String) X

namespace Scenario
variable {M R N X V : Type}

class ReadAs (R X : Type) where
  read : R → X

instance : ReadAs R Unit := ⟨fun _ => ()⟩
@[default_instance] instance : ReadAs R R := ⟨id⟩

def issue [ReadAs R X] (name : String) (run : M → Outcome M R N) : Scenario M R N X := do
  let state ← get
  let result := run state.model
  set {state with
    model := result.model, last := some result
    steps := state.steps.push (name,state.thorough)}
  return ReadAs.read result.returned

def see (o : Observer M V) : Scenario M R N V := do return o.sees (← get).model

private def latest (missing : String) : Scenario M R N (Outcome M R N) := do
  let state ← get
  let some result := state.last |
    throw s!"after {state.steps.size} steps: nothing has been done yet, so nothing was {missing}"
  return result

def returned : Scenario M R N R := do return (← latest "handed back").returned
def announced : Scenario M R N (List N) := do return (← latest "announced").announced

def quickly (body : Scenario M R N X) : Scenario M R N X := do
  let outer := (← get).thorough
  modify fun s => {s with thorough := false}
  let value ← body
  modify fun s => {s with thorough := outer}
  return value

def times (count : Nat) (body : Scenario M R N X) : Scenario M R N Unit := do
  for _ in [:count] do discard body

def check (location : String) (holds : Bool) (details : Unit → String) :
    Scenario M R N Unit := do
  unless holds do
    throw s!"after {(← get).steps.size} steps: {location}{details ()}"

class Explain (T : Type) where
  values : T → T → String

instance (priority := low) : Explain X := ⟨fun _ _ => ""⟩
instance [Repr X] : Explain X where
  values actual expected :=
    "\n  expected:       " ++ reprStr expected ++ "\n  the rules give: " ++ reprStr actual

def checkEq {T : Type} [Explain T] (location : String) (actual expected : T)
    [Decidable (actual = expected)] : Scenario M R N Unit :=
  check location (decide (actual = expected)) fun _ => Explain.values actual expected

end Scenario

class Initial (M : Type) where
  start : M

inductive Verdict where
  | failure (message : String)
  | success (steps : Array (String × Bool))

def validate {M R N : Type} [Initial M] (body : Scenario M R N Unit) : Verdict :=
  match body.run {model := Initial.start} with
  | .error msg => .failure msg
  | .ok (_,state) => .success state.steps

open Lean Elab Command Meta

elab "expect " condition:term : term => do
  let file ← getFileMap
  let line := file.toPosition ((← getRef).getPos?.getD 0)
  let source := String.Pos.Raw.extract file.source (condition.raw.getPos?.getD 0)
    (condition.raw.getTailPos?.getD 0)
  let location := quote s!"{← getFileName}:{line.line}: expect {source}"
  let call ← match condition with
    | `($actual = $expected) =>
      `(Scenario.checkEq $location $actual $expected)
    | _ => `(Scenario.check $location (decide $condition) (fun _ => ""))
  Term.elabTerm call none

syntax (name := actionAttr) "action" (ppSpace str)? : attr
syntax (name := scenarioAttr) "scenario " str : attr
syntax (name := observerAttr) "observer" : attr

initialize actions : EnvExtension (Array Name) ← registerEnvExtension (pure #[])

initialize registerBuiltinAttribute {
  name := `actionAttr
  descr := "A callable action"
  add := fun name _ _ => modifyEnv fun env => actions.modifyState env (·.push name)
}

initialize registerBuiltinAttribute {
  name := `observerAttr
  descr := "An observer"
  add := fun _ _ _ => pure ()
}

initialize scripts : EnvExtension (Array (String × Array (String × Bool))) ←
  registerEnvExtension (pure #[])

private unsafe def evaluateBody (name : Name) : CoreM Verdict := MetaM.run' do
  let call ← try mkAppM ``validate #[mkConst name] catch _ =>
    throwError "`@[scenario]` goes on a definition of type `Scenario Unit`"
  evalExpr Verdict (mkConst ``Verdict) call

@[implemented_by evaluateBody]
private opaque evaluate (name : Name) : CoreM Verdict

initialize registerBuiltinAttribute {
  name := `scenarioAttr
  applicationTime := .afterCompilation
  descr := "Check a scenario on declaration"
  add := fun name stx _ => do
    let some title := stx[1].isStrLit? | throwError "expected a scenario title"
    match ← evaluate name with
    | .failure failure => throwError "the rules do not meet the scenario \"{title}\"\n{failure}"
    | .success steps => modifyEnv fun env => scripts.modifyState env (·.push (title,steps))
}

elab "declare_actions" : command => do
  let names := actions.getState (← getEnv)
  if names.isEmpty then throwError "no actions"
  modifyEnv fun env => actions.setState env #[]
  let mut signature := none
  for name in names do
    let (types,binders,args) ← liftTermElabM do
      forallTelescope (← getConstInfo name).type fun xs result => do
        unless result.isAppOfArity ``Outcome 3 && !xs.isEmpty do throwError "expected an action"
        let inputs := xs.extract 1 xs.size
        let args ← inputs.mapM fun x => do pure (mkIdent (← x.fvarId!.getUserName))
        let binders ← inputs.zip args |>.mapM fun (x,id) => do
          let ty ← PrettyPrinter.delab (← inferType x)
          `(bracketedBinder| ($id : $ty))
        return (result.getAppArgs,binders,args)
    let model ← liftTermElabM (PrettyPrinter.delab types[0]!)
    let response ← liftTermElabM (PrettyPrinter.delab types[1]!)
    let notice ← liftTermElabM (PrettyPrinter.delab types[2]!)
    let scenarioType := mkIdent `Scenario
    if let some previous := signature then
      unless types == previous do throwError "actions must share a model, response and notice type"
    else
      signature := some types
      elabCommand (← `(command| abbrev $scenarioType:ident := Reglur.Scenario $model $response $notice))
      elabCommand (← `(command| instance : Initial $model where start := {}))
    let step := mkIdent (.mkSimple name.getString!)
    let fn := mkIdent name
    elabCommand (← `(command| def $step:ident $binders:bracketedBinder* {X : Type}
        [Scenario.ReadAs $response X] : $scenarioType X :=
      Scenario.issue $(quote name.getString!) (fun m => $fn m $args:ident*)))

end Reglur
