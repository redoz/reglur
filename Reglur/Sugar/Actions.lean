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
  step      : TaggedAction
  rule      : Name
  model     : Name
  returned  : Term
  announced : Term
  /-- The action's inputs: everything after the model. -/
  inputs    : Array (Ident × Term)

/-- Write a type back out as it would be typed, with full names so that it
means the same wherever it is used. -/
def typeAsWritten (type : Expr) : MetaM Term :=
  withOptions (pp.fullNames.set · true) (PrettyPrinter.delab type)

def signatureOf (step : TaggedAction) : MetaM ActionSignature := do
  let rule ← if step.requestCtor.isSome then do
    let handlers := (handlerExt.getState (← getEnv)).filter (·.1 == step.declaration)
    match handlers with
    | #[] => throwError "action `{step.declaration}` needs a model function tagged `@[handler]`"
    | #[(_, handler)] => pure handler
    | _ => throwError "action `{step.declaration}` has multiple handlers"
  else pure step.declaration
  let info ← getConstInfo rule
  forallTelescope info.type fun inputs result => do
    let some model := inputs[0]?
      | throwError "the rule `{rule}` must take the model as its first input"
    let .const modelName _ := (← inferType model).consumeMData
      | throwError "the first input of `{rule}` must be the model, a type with a name"
    let (``Reglur.Outcome, #[_, returned, announced]) := (← whnfR result).getAppFnArgs
      | throwError "the rule `{rule}` must give back a `Reglur.Outcome`"
    let namedInput := fun (input : Expr) => do
      let declaration ← input.fvarId!.getDecl
      if declaration.userName.hasMacroScopes then
        throwError "every input of the rule `{rule}` needs a name"
      return (mkIdent declaration.userName, ← typeAsWritten declaration.type)
    let named ← match step.requestCtor with
      | none => (inputs.extract 1 inputs.size).mapM namedInput
      | some ctor => do
        unless inputs.size == 2 do throwError "a handler takes only the model and the action request"
        forallTelescope (← getConstInfo ctor).type fun fields _ => fields.mapM namedInput
    return { step, rule, model := modelName, returned := ← typeAsWritten returned,
             announced := ← typeAsWritten announced, inputs := named }

syntax (name := declareActions)
  (docComment)? "declare_actions" (&" starting" &" from " term)? : command

elab_rules : command
  | `($[$doc:docComment]? declare_actions $[starting from $start?]?) => do
    let alreadyDeclared := (declaredExt.getState (← getEnv)).map (·.model)
    let tagged := actionExt.getState (← getEnv)
    let signatures ← liftTermElabM do tagged.mapM fun step => signatureOf step
    let signatures := signatures.filter fun signature => !alreadyDeclared.contains signature.model
    let some first := signatures[0]?
      | throwError "there are no rules tagged `@[action]` to gather"
    if let some other := signatures.find? (·.model != first.model) then
      throwError "the rules `{first.rule}` and `{other.rule}` are about different models"
    let namespaceName ← getCurrNamespace
    let model := mkCIdent first.model
    let actionType := mkIdent `Action
    let scenarioType := mkIdent `Scenario
    let performName := mkIdent `perform
    let startName := first.model ++ `fresh
    let modelInput ← if signatures.any (·.step.inputs.contains `model) then
      pure (mkIdent (← liftCoreM <| mkFreshUserName `model))
    else pure (mkIdent `model)

    let cases ← signatures.mapM fun signature => do
      let binders ← signature.inputs.mapM fun (input, type) => `(bracketedBinder| ($input : $type))
      `(Lean.Parser.Command.ctor| | $(mkIdent signature.step.short):ident $binders*)
    elabCommand (← `(
      $[$doc:docComment]?
      inductive $actionType where
        $cases*
      deriving Repr, DecidableEq, Inhabited))

    let alternatives ← signatures.mapM fun signature => do
      let case := mkIdent (`Action ++ signature.step.short)
      let inputs := signature.inputs.map (·.1)
      if let some ctor := signature.step.requestCtor then
        `(Lean.Parser.Term.matchAltExpr|
          | $case $inputs* => $(mkCIdent signature.rule) $modelInput ($(mkCIdent ctor) $inputs*))
      else
        `(Lean.Parser.Term.matchAltExpr|
          | $case $inputs* => $(mkCIdent signature.rule) $modelInput $inputs*)
    elabCommand (← `(
      /-- Carry out one action. -/
      def $performName ($modelInput : $model) :
          $actionType → Reglur.Outcome $model $(first.returned) $(first.announced)
        $alternatives:matchAlt*))

    elabCommand (← `(
      /-- A scenario for this model. A whole scenario is a `Scenario Unit`. -/
      abbrev $scenarioType :=
        Reglur.Scenario $model $actionType $(first.returned) $(first.announced)))

    for signature in signatures do
      let short := signature.step.short
      if namespaceName ++ short == signature.rule then
        throwError "the step for `{signature.rule}` would take its name: put the rule in the \
          model's namespace, as `{first.model.getString!}.{short}`"
      let binders ← signature.inputs.mapM fun (input, type) => `(bracketedBinder| ($input : $type))
      let inputs := signature.inputs.map (·.1)
      let docs ← findDocString? (← getEnv) signature.step.declaration
      let step := mkIdent short
      elabCommand (← `(
        def $step {givenBack : Type} [Reglur.Scenario.GivesBack $(first.returned) givenBack]
            $binders* : $scenarioType givenBack :=
          Reglur.Scenario.act ($(mkIdent (`Action ++ short)) $inputs*)))
      if let some docs := docs then
        liftCoreM <| addDocStringCore (namespaceName ++ short) docs

    let start ← match start? with
      | some start => pure start
      | none => `({})
    elabCommand (← `(
      /-- The model every scenario starts from. -/
      def $(mkIdent (`_root_ ++ startName)) : $model := $start))

    modifyEnv (declaredExt.addEntry · {
      steps := signatures.map (·.step)
      model := first.model, action := namespaceName ++ `Action,
      perform := namespaceName ++ `perform, start := startName })

end Reglur.Sugar
