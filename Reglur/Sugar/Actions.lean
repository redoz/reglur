import Lean
import Reglur.Scenario
import Reglur.Sugar.Registry

/-!
# `@[action]` and `declare_actions`

An action can declare its inputs separately from its model handler:

    @[action "insert a {coin}"]
    structure Insert where
      coin : Coin

    @[handler]
    def Model.acceptCoin (model : Model) (request : Insert) : Outcome := ...

Or declare both together:

    /-- Insert a coin. -/
    @[action "insert a {coin}"]
    def Model.insert (model : Model) (coin : Coin) : Outcome := ...

The text is how the action reads in a report: a failing step is shown as
"insert a dime". Each `{...}` names one of the rule's inputs, and its value is
written the way a driver sees it. The text can be left out, as `@[action]`, and
the action is then shown as the JSON that is sent to the driver.

After the last one comes

    /-- Everything that can be done to the machine. -/
    declare_actions

which makes, in the current namespace:

* `Action`, a type with one case for each tagged rule: `Action.insert coin`.
* `Action.input.insert`, which gets the input from an insert request.
* `perform`, which carries an action out by calling its rule.
* `Scenario`, the type of a scenario for this model, so `Scenario Unit`.
* One step for each action, for scenarios to use: `insert coin`. On a line of
  its own a step gives back nothing. Anywhere else it gives back what the
  action handed back: `let result ← insert coin`.
* `Model.fresh`, the model every scenario starts from: the model with every
  field at its default value. `declare_actions starting from Gate.empty` uses
  another one.

Every one of these can be written by hand instead; see `Scenario.lean`.
-/

namespace Reglur.Sugar

open Lean Elab Command Meta

/-- What `declare_actions` needs to know about one rule. -/
structure ActionSignature where
  step : TaggedAction
  rule : Name
  model : Name
  outcome : Expr
  returned : Term
  announced : Term
  /-- The action's inputs: everything after the model. -/
  inputs : Array (Ident × Term)

/--
Write a type back out as it would be typed, with full names so that it
means the same wherever it is used.
-/
def typeAsWritten (type : Expr) : MetaM Term :=
  withOptions (pp.fullNames.set · true) (PrettyPrinter.delab type)

def actionHandler (step : TaggedAction) : MetaM Name := do
  if step.requestCtor.isSome then
    let handlers := (handlerExt.getState (← getEnv)).filter (·.1 == step.declaration)
    match handlers with
    | #[] => throwError "action `{step.declaration}` needs a model function tagged `@[handler]`"
    | #[(_, handler)] => pure handler
    | _ => throwError "action `{step.declaration}` has multiple handlers"
  else
    pure step.declaration

def signatureOf (step : TaggedAction) : MetaM ActionSignature := do
  let rule ← actionHandler step
  let info ← getConstInfo rule
  forallTelescope info.type fun inputs result => do
    let some model := inputs[0]?
      | throwError "the rule `{rule}` must take the model as its first input"
    unless (← model.fvarId!.getDecl).binderInfo == .default do
      throwError "the model of `{rule}` must be an explicit input"
    let .const modelName _ := (← inferType model).consumeMData
      | throwError "the first input of `{rule}` must be the model, a type with a name"
    let (``Reglur.Outcome, #[outModel, returned, announced]) := (← whnfR result).getAppFnArgs
      | throwError "the rule `{rule}` must give back a `Reglur.Outcome`"
    unless ← isDefEq outModel (← inferType model) do
      throwError "the outcome of `{rule}` must use the input model"
    let namedInput := fun (input : Expr) => do
      let declaration ← input.fvarId!.getDecl
      unless declaration.binderInfo == .default do
        throwError "every input of the rule `{rule}` must be explicit"
      if declaration.userName.hasMacroScopes then
        throwError "every input of the rule `{rule}` needs a name"
      if declaration.type.consumeTypeAnnotations.hasFVar then
        throwError "every input of the rule `{rule}` needs a fixed type"
      if step.requestCtor.isNone && declaration.type.containsFVar model.fvarId! then
        throwError "an input default of `{rule}` cannot read the model"
      return (mkIdent declaration.userName, ← typeAsWritten declaration.type)
    let named ←
      match step.requestCtor with
      | none => (inputs.extract 1 inputs.size).mapM namedInput
      | some ctor => do
        unless inputs.size == 2 do
          throwError "a handler takes only the model and the action request"
        forallTelescope (← getConstInfo ctor).type fun fields _ => fields.mapM namedInput
    unless (named.toList.map (·.1.getId)).Nodup do
      throwError "the inputs of `{rule}` must have distinct names"
    return {
      step
      rule
      model := modelName
      outcome := result
      returned := ← typeAsWritten returned
      announced := ← typeAsWritten announced
      inputs := named
    }

private def declareProjection (signature : ActionSignature) (onlyCase : Bool)
    : CommandElabM Unit := do
  let step := signature.step
  let inputs := signature.inputs.map (·.1)
  let (type, value) ←
    show CommandElabM (Term × Term) from do
      if let some ctor := step.requestCtor then
        return (mkCIdent step.declaration, ← `($(mkCIdent ctor) $inputs*))
      let some (name, last) := signature.inputs.back?
        | return (← `(Unit), ← `(()))
      let mut type := last
      let mut value : Term := name
      for (input, arg) in signature.inputs.pop.reverse do
        type ← `($arg × $type)
        value ← `(($input, $value))
      return (type, value)
  let ctor := mkIdent (`Action ++ step.short)
  let name := mkIdent (`Action.input ++ step.short)
  let mut cases := #[← `(Lean.Parser.Term.matchAltExpr| | $ctor $inputs* => some $value)]
  unless onlyCase do
    cases := cases.push (← `(Lean.Parser.Term.matchAltExpr| | _ => none))
  elabCommand (← `(def $name : $(mkIdent `Action) → Option $type $cases:matchAlt*))

syntax (name := declareActions) (docComment)? "declare_actions" (&" starting" &" from " term)?
  : command

elab_rules : command
  | `($[$doc:docComment]? declare_actions $[starting from $start?]?) => do
    liftCoreM <| checkAnnotations fun role _ => role == `step || role == `handler
    let alreadyDeclared := (declaredExt.getState (← getEnv)).map (·.model)
    let tagged := actionExt.getState (← getEnv)
    let signatures ← liftTermElabM do tagged.mapM fun step => signatureOf step
    let signatures := signatures.filter fun signature => ! alreadyDeclared.contains signature.model
    let some first := signatures[0]?
      | throwError "there are no rules tagged `@[action]` to gather"
    unless (signatures.toList.map (·.step.short)).Nodup do
      throwError "the steps must have distinct names"
    if let some other := signatures.find? (·.model != first.model) then
      throwError "the rules `{first.rule}` and `{other.rule}` are about different models"
    for other in signatures do
      unless ← liftTermElabM (isDefEq first.outcome other.outcome) do
        throwError "the rules `{first.rule}` and `{other.rule}` have incompatible outcomes"
    let namespaceName ← getCurrNamespace
    let model := mkCIdent first.model
    let actionType := mkIdent `Action
    let scenarioType := mkIdent `Scenario
    let performName := mkIdent `perform
    let startName := first.model ++ `fresh
    let modelInput ←
      if signatures.any (·.step.inputs.contains `model) then
        pure (mkIdent (← liftCoreM <| mkFreshUserName `model))
      else
        pure (mkIdent `model)

    let cases ←
      signatures.mapM fun signature => do
        let binders ←
          signature.inputs.mapM fun (input, type) => `(bracketedBinder| ($input : $type))
        `(Lean.Parser.Command.ctor| | $(mkIdent signature.step.short):ident $binders*)
    elabCommand
      (← `(
        $[$doc:docComment]?
        inductive $actionType where
          $cases*
        deriving Repr, DecidableEq, Inhabited))

    let alternatives ←
      signatures.mapM fun signature => do
        let case := mkIdent (`Action ++ signature.step.short)
        let inputs := signature.inputs.map (·.1)
        if let some ctor := signature.step.requestCtor then
          `(Lean.Parser.Term.matchAltExpr|
            | $case $inputs* => $(mkCIdent signature.rule) $modelInput ($(mkCIdent ctor) $inputs*))
        else
          `(Lean.Parser.Term.matchAltExpr|
            | $case $inputs* => $(mkCIdent signature.rule) $modelInput $inputs*)
    elabCommand
      (← `(
        /-- Carry out one action. -/
        def $performName ($modelInput : $model) :
            $actionType → Reglur.Outcome $model $(first.returned) $(first.announced)
          $alternatives:matchAlt*))

    elabCommand
      (← `(
        /-- A scenario for this model. A whole scenario is a `Scenario Unit`. -/
        abbrev $scenarioType :=
          Reglur.Scenario $model $actionType $(first.returned) $(first.announced)))
    elabCommand
      (← `(
        abbrev $(mkIdent `Scenario.Example) :=
          Reglur.Scenario.Example $model $actionType $(first.returned) $(first.announced)))

    for signature in signatures do
      let short := signature.step.short
      unless signature.step.isFixture do
        declareProjection signature (signatures.size == 1)
      if namespaceName ++ short == signature.rule then
        throwError "the step for `{signature.rule}` would take its name: put the rule in the \
          model's namespace, as `{first.model.getString!}.{short}`"
      let binders ← signature.inputs.mapM fun (input, type) => `(bracketedBinder| ($input : $type))
      let inputs := signature.inputs.map (·.1)
      let docs ← findDocString? (← getEnv) signature.step.declaration
      let step := mkIdent short
      elabCommand
        (← `(
          def $step {givenBack : Type} [Reglur.Scenario.GivesBack $(first.returned) givenBack]
              $binders* : $scenarioType givenBack :=
            Reglur.Scenario.act ($(mkIdent (`Action ++ short)) $inputs*) $(quote signature.step.isFixture)))
      if let some docs := docs then
        liftCoreM <| addDocStringCore (namespaceName ++ short) docs

    let start ←
      match start? with
      | some start => pure start
      | none => `({})
    elabCommand
      (← `(
        /-- The model every scenario starts from. -/
        def $(mkIdent (`_root_ ++ startName)) : $model := $start))

    modifyEnv (declaredExt.addEntry · {
      steps := signatures.map (·.step)
      model := first.model
      action := namespaceName ++ `Action
      perform := namespaceName ++ `perform
      start := startName
    })

end Reglur.Sugar
