import Lean
import Reglur.Definition
import Reglur.Wire
import Reglur.Sugar.Registry
import Reglur.Sugar.Actions
import Reglur.Sugar.Scenarios
import Reglur.Sugar.Vocabulary
import Reglur.Domain
import Reglur.Rules
import Reglur.Laws
import Reglur.Sugar.Catalog
import Reglur.Sugar.UseCases

/-!
# `declare_rulebook`

    /-- The rulebook for the vending machine. -/
    declare_rulebook "vending machine" where
      pickAction := pickNextAction
      randomScenarios := 100

gathers everything written so far into a definition called `rulebook`:

* the actions, from `declare_actions`;
* every observer tagged `@[observer]`;
* every scenario tagged `@[scenario]` or `@[scenario "..."]`.

It also derives `Lean.ToJson` for the rulebook's types where that is missing,
and works out the vocabulary for the tools that write drivers.

The lines after `where` set any other field of `Reglur.Rulebook`.

Without the sugar this is one structure, written out; see `Definition.lean`.
-/

namespace Reglur.Sugar

open Lean Elab Command Meta

syntax reglurField := ident " := " term

-- Lean elaborates a structure literal in constructor order. Check the author's
-- values once in source order, then embed the checked terms in the literal.
open Lean.Parser.Term (structInstField) in
elab "reglur_fields% " catalog:str "{" generated:structInstField,* "}" "[" options:reglurField,* "]"
    : term <= expected => do
  let mut fields := generated.getElems
  let mut metadata := catalog.getString
  for option in options.getElems do
    let `(reglurField| $key:ident := $value) := option
      | throwUnsupportedSyntax
    let ty ←
      withLocalDeclD `book expected fun book => do
        inferType (← mkAppM (``Reglur.Rulebook ++ key.getId) #[book])
    let expr ← Term.elabTermEnsuringType value ty
    Term.synthesizeSyntheticMVarsNoPostponing
    let expr ← instantiateMVars expr
    if key.getId == `participants then
      let data ← ofExcept (Json.parse metadata)
      metadata := (← attachRequesterRoles data expr).compress
    let checked ← Term.exprToSyntax expr
    fields := fields.push (← `(Lean.Parser.Term.structInstField| $key:ident := $checked))
  fields := fields.push (← `(Lean.Parser.Term.structInstField| catalog := $(quote metadata)))
  Term.elabTerm (← `({ $fields:structInstField,* })) expected

syntax (name := declareRulebook)
  (docComment)? "declare_rulebook " str (" where" manyIndent(reglurField))?
  : command

elab_rules : command
  | `($[$doc:docComment]? declare_rulebook $title $[where $fields*]?) => do
    let namespaceName ← getCurrNamespace
    let everyDeclared := declaredExt.getState (← getEnv)
    let declared ←
      match everyDeclared.filter (·.action == namespaceName ++ `Action) with
      | #[declared] => pure declared
      | _ =>
        match everyDeclared with
        | #[declared] => pure declared
        | #[] => throwError "no actions are declared: `declare_actions` must come first"
        | _ =>
          throwError "more than one set of actions is declared, and none of them in \
            `{namespaceName}`"

    if (← getEnv).contains (namespaceName ++ `rulebook) then
      throwError "a rulebook is already declared in this namespace"
    let mut assigned := [
      `name, `chapters, `catalog, `start, `perform, `isFixture, `stepKind, `stepSource,
      `observers, `scenarios, `vocabulary, `title
    ]
    let options := fields.getD #[]
    for field in options do
      let `(reglurField| $name:ident := $_) := field
        | throwUnsupportedSyntax
      if assigned.contains name.getId then
        throwErrorAt name "field `{name}` has already been specified"
      unless [
          `laws, `pickAction, `randomScenarios, `shortest, `longest, `participants, `tags,
          `useCases, `families, `goals,
          `processes, `processDepth, `processBudget, `fieldFormats, `diagramNotes, `sourceLink
        ].contains name.getId do
        throwErrorAt name "unknown rulebook field `{name}`"
      assigned := name.getId :: assigned

    liftCoreM <| checkAnnotations fun role name =>
      [`requirement, `proof, `domain].contains role && namespaceName.isPrefixOf name
    let (observers, scenarios, returned, announced, views) ←
      liftTermElabM do
        let observers ←
          (observerExt.getState (← getEnv)).filterM fun observer =>
            return (← observerTypes observer).1 == declared.model
        let scenarios := (scenarioExt.getState (← getEnv)).filter (·.model == declared.model)
        checkAnnotations fun role name =>
          (role == `observer && observers.contains name)
            || ([`scenario, `illustration].contains role && scenarios.any (·.name == name))
        let (returned, announced) ← outcomeTypes declared
        let views ← observers.mapM fun observer => return (← observerTypes observer).2
        return (observers, scenarios, returned, announced, views)

    let vocabulary ← liftTermElabM <| describeRulebook title.getString declared observers
    ensureToJson (mkConst declared.action)
    let decoder ← actionDecoder (mkConst declared.action)
    ensureToJson returned
    ensureToJson announced
    for view in views do
      ensureToJson view

    -- How each action reads in a report: its title with its inputs filled in.
    let environment ← getEnv
    let tagged := declared.steps
    let kinds ←
      tagged.mapM fun step => do
        let ctor := mkCIdent (declared.action ++ step.short)
        let kind ←
          match step.kind with
          | .action => `(Reglur.StepKind.action)
          | .event => `(Reglur.StepKind.event)
          | .fixture => `(Reglur.StepKind.fixture)
        `(Lean.Parser.Term.matchAltExpr| | $ctor .. => $kind)
    let stepKind ← `(fun $kinds:matchAlt*)
    let sources ←
      tagged.mapM fun step => do
        let ctor := mkCIdent (declared.action ++ step.short)
        `(Lean.Parser.Term.matchAltExpr| | $ctor .. => some $(quote step.declaration))
    let stepSource ← `(fun $sources:matchAlt*)
    let titles ←
      tagged.mapM fun tagged => do
        let case := mkCIdent (declared.action ++ tagged.short)
        let inputs := tagged.inputs.toArray.map mkIdent
        let pieces ←
          match tagged.title.map titlePieces with
          | none => pure none
          | some (.ok pieces) => pure (some pieces)
          | some (.error problem) => throwError "the title of `{tagged.declaration}` has {problem}"
        match pieces with
        | none =>
          let blanks ← inputs.mapM fun _ => `(_)
          `(Lean.Parser.Term.matchAltExpr| | $case $blanks* => none)
        | some pieces =>
          let mut text : Term ← `("")
          for piece in pieces do
            text ←
              match piece with
              | .words words => `($text ++ $(quote words))
              | .input name => `($text ++ Reglur.shown $(mkIdent name))
          `(Lean.Parser.Term.matchAltExpr| | $case $inputs* => some $text)
    let titleOf ← `(fun $titles:matchAlt*)

    let model := mkCIdent declared.model
    let returnedType ← liftTermElabM <| typeAsWritten returned
    let announcedType ← liftTermElabM <| typeAsWritten announced
    let observerTerms ←
      observers.mapM fun observer => `(($(mkCIdent observer) : Reglur.AnyObserver $model))
    let scenarioTerms ←
      scenarios.mapM fun story => do
        let value := mkCIdent story.name
        let steps ←
          if story.illustrates.isSome then `(Reglur.Scenario.Example.steps $value) else `($value)
        `(($(quote story.title), $steps))
    let mut members := tagged.map (·.declaration) ++ observers ++ scenarios.map (·.name)
    for (name, _) in Domain.registry.getState environment do
      if namespaceName.isPrefixOf name then members := members.push name
    for (name, _) in ruleExt.getState environment do
      if namespaceName.isPrefixOf name then members := members.push name
    for (name, _) in lawExt.getState environment do
      if namespaceName.isPrefixOf name then members := members.push name
    let chapters ← chaptersFor environment namespaceName members
    saveSourceTerms
    let catalog ←
      liftTermElabM do
        let mut snapshots := #[]
        for observer in observers, view in views do
          let some type := view.constName?
            | continue
          let .lit (.strVal display) ← whnf (← mkAppM ``Reglur.Observer.name #[mkConst observer])
            | continue
          snapshots := snapshots.push (display, type)
        catalogFor namespaceName chapters tagged scenarios snapshots
    let chapterTerm ← liftTermElabM <| typeAsWritten (toExpr chapters)
    let generated : Array (TSyntax ``Lean.Parser.Term.structInstField) := #[
      ← `(Lean.Parser.Term.structInstField| name := $title),
      ← `(Lean.Parser.Term.structInstField| chapters := $chapterTerm),
      ← `(Lean.Parser.Term.structInstField| start := $(mkCIdent declared.start)),
      ← `(Lean.Parser.Term.structInstField| perform := $(mkCIdent declared.perform)),
      ← `(Lean.Parser.Term.structInstField| stepKind := $stepKind),
      ← `(Lean.Parser.Term.structInstField| stepSource := $stepSource),
      ← `(Lean.Parser.Term.structInstField| decodeAction := $decoder),
      ← `(Lean.Parser.Term.structInstField| observers := [$observerTerms,*]),
      ← `(Lean.Parser.Term.structInstField| scenarios := [$scenarioTerms,*]),
      ← `(Lean.Parser.Term.structInstField| vocabulary := some $(quote vocabulary.compress)),
      ← `(Lean.Parser.Term.structInstField| title := $titleOf)
    ]
    elabCommand
      (← `(
        $[$doc:docComment]?
        def $(mkIdent `rulebook) :
            Reglur.Rulebook $model $(mkCIdent declared.action) $returnedType $announcedType :=
          reglur_fields% $(quote catalog.compress) { $generated:structInstField,* } [ $options:reglurField,* ]))

end Reglur.Sugar
