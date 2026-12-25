import Lean
import Reglur.Outcome
import Reglur.Sugar.SourceInfo

/-!
# Writing actions as rules

A rulebook's actions can be written as plain Lean functions. This file adds a
way of writing them that reads top to bottom, one rule per line:

    rules for machine : Machine, handing back Returned, announcing Notice

    /-- Add items to a slot. -/
    action restock (slot : Nat) (count : Nat)
      refuse unknownSlot if slot ≥ slotCount
      refuse slotFull    if machine.stockOf slot + count > slotCapacity
      machine.stock := machine.stock.modify slot (· + count)
      hand back accepted

    end rules

`rules for` names the thing the actions work on and says what they hand back
and announce. Each `action` becomes a function of that name. `end rules`
gathers the actions into a type `Action`, with one case for each, and a
function `perform` that carries one out.

Inside an action the cases of what is handed back, of what is announced and of
the reasons for refusing can be named without a prefix: `accepted`, not
`Returned.accepted`.

## The lines of an action

* `refuse REASON if CONDITION`: stop here. Nothing changes, nothing is
  announced, and `Returned.refused REASON` is handed back, even if earlier
  lines made changes.
* `let NAME := VALUE`: a name for something, for the lines below.
* `let PATTERN := VALUE else refuse REASON`: the same, when the value may not
  have the expected shape. Use `else hand back VALUE` to finish successfully instead.
* `machine.field := VALUE`: change part of what is remembered. Later lines see
  the change. `before` is always what was remembered when the action began.
* `announce NOTICE`, or `announce NOTICE if CONDITION`.
* `hand back VALUE`: finish, keeping the changes. `hand back VALUE if
  CONDITION` finishes there only when the condition holds.

The last line must be a `hand back` or a `refuse` without a condition.

## Rules for every action

    whenever machine.exactChangeOnly ≠ before.exactChangeOnly,
      announce exactChangeLight machine.exactChangeOnly

A `whenever` is checked each time an action finishes without refusing, and
what it announces comes after what the action announced. It goes before the
actions.

Everything here turns into ordinary definitions made of `if`, `match` and
`let`, so that laws about them can be proved in the usual way.
-/

namespace Reglur.Syntax

open Lean Elab Command

declare_syntax_cat reglur_step (behavior := both)

syntax "refuse " term : reglur_step
syntax "refuse " term " if " term : reglur_step
syntax "hand " &"back " term : reglur_step
syntax "hand " &"back " term " if " term : reglur_step
syntax "announce " term : reglur_step
syntax "announce " term " if " term : reglur_step
syntax "let " term " := " term : reglur_step
syntax "let " term " := " term " else " reglur_step : reglur_step
syntax ident " := " term : reglur_step

syntax reglurParam := "(" ident+ " : " term ")"

syntax (name := rulesFor)
  "rules " "for " ident " : " term ", " &"handing " &"back " term ", " &"announcing " term
  : command
syntax (name := wheneverRule) (docComment)? "whenever " term ", " many1Indent(reglur_step) : command
syntax (name := actionRule)
  (docComment)? "action " ident (ppSpace reglurParam)* many1Indent(reglur_step)
  : command
syntax (name := rulesEnd) (docComment)? "end " "rules" : command

/-- The rules being written, between `rules for` and `end rules`. -/
structure OpenRules where
  owner : Name
  header : Syntax
  state : Ident
  stateType : Term
  returned : Term
  announced : Term
  /--
  The types whose cases can be named without a prefix inside an action:
  what is handed back, what is announced, and the reasons for refusing.
  -/
  cases : Array Ident := #[]
  /-- What each `whenever` adds to the announcements: lists of `announced`. -/
  whenevers : Array Term := #[]
  /-- Each action so far, with the name and type of each of its inputs. -/
  actions : Array (Ident × Array (Ident × Term)) := #[]

initialize openRules : EnvExtension (Option OpenRules) ← registerEnvExtension (pure none)

def getOpenRules (keyword : String) : CommandElabM OpenRules := do
  match openRules.getState (← getEnv) with
  | some current =>
    unless current.owner == (← getCurrNamespace) do
      throwError "`{keyword}` must be in the namespace of `rules for`"
    return current
  | none => throwError "`{keyword}` belongs between `rules for ...` and `end rules`"

/--
What `before` means inside an action. Written by the author, so it carries
no macro scope.
-/
def beforeIdent : Ident := mkIdent `before

structure StepContext where
  current : OpenRules
  /-- The announcements made so far, in the action being expanded. -/
  notes : Ident
  finish : Ident

def StepContext.refused (ctx : StepContext) (reason : Term) : CommandElabM Term :=
  `({ returned := (.refused $reason : $(ctx.current.returned)), announced := [],
      model := $beforeIdent })

def StepContext.finished (ctx : StepContext) (returned : Term) : CommandElabM Term := do
  let mut announced : Term := ctx.notes
  unless ctx.current.whenevers.isEmpty do
    announced ← `($announced ++ $(ctx.finish) $(ctx.current.state))
  `({ returned := ($returned : $(ctx.current.returned)), announced := $announced,
      model := $(ctx.current.state) })

/-- The list that one `announce` line adds. -/
def announcement (announcedType : Term) : TSyntax `reglur_step → CommandElabM Term
  | `(reglur_step| announce $notice) => `([($notice : $announcedType)])
  | `(reglur_step| announce $notice if $condition) =>
    `(if $condition then [($notice : $announcedType)] else [])
  | other => throwErrorAt other "only `announce` can be used here"

private def checkBinding (state : Ident) (stx : Syntax) : CommandElabM Unit := do
  if let some id :=
      stx.find? (fun s => s.isIdent && (s.getId == `before || s.getId == state.getId)) then
    throwErrorAt id "`{id.getId}` is reserved for the model"

/-- Turn the lines of an action into one term. -/
partial def expandSteps (ctx : StepContext) : List (TSyntax `reglur_step) → CommandElabM Term
  | [] => throwError "an action must end with `hand back ...` or `refuse ...`"
  | step :: rest => do
    let state := ctx.current.state
    let last (outcome : Term) : CommandElabM Term := do
      if let next :: _ := rest then
        throwErrorAt next "nothing can follow a `hand back` or `refuse` that has no condition"
      return outcome
    match step with
    | `(reglur_step| refuse $reason) => last (← ctx.refused reason)
    | `(reglur_step| refuse $reason if $condition) =>
      let refused ← ctx.refused reason
      let otherwise ← expandSteps ctx rest
      `(if $condition then $refused else $otherwise)
    | `(reglur_step| hand back $returned) =>
      last (← ctx.finished returned)
    | `(reglur_step| hand back $returned if $condition) =>
      let finished ← ctx.finished returned
      let otherwise ← expandSteps ctx rest
      `(if $condition then $finished else $otherwise)
    | `(reglur_step| let $pattern := $value) =>
      checkBinding state pattern
      if pattern.raw.isIdent then
        `(let $(⟨pattern.raw⟩):ident := $value; $(← expandSteps ctx rest))
      else
        `(match $value:term with | $pattern => $(← expandSteps ctx rest))
    | `(reglur_step| let $pattern := $value else $otherwise) =>
      checkBinding state pattern
      let otherwise ←
        match otherwise with
        | `(reglur_step| refuse $_) | `(reglur_step| hand back $_) => expandSteps ctx [otherwise]
        | _ => throwErrorAt otherwise "expected `refuse ...` or `hand back ...` with no condition"
      `(match $value:term with
        | $pattern => $(← expandSteps ctx rest)
        | _ => $otherwise)
    | `(reglur_step| $target:ident := $value) =>
      let name := target.getId
      if name == state.getId then
        `(let $state:ident := $value; $(← expandSteps ctx rest))
      else if name.getRoot == state.getId then
        let field := mkIdentFrom target (name.replacePrefix name.getRoot .anonymous)
        `(let $state:ident := { $state with $field:ident := $value }; $(← expandSteps ctx rest))
      else
        throwErrorAt target "only `{state.getId}` and its parts can be changed"
    | announce =>
      let more ← announcement ctx.current.announced announce
      `(let $(ctx.notes):ident := $(ctx.notes) ++ $more; $(← expandSteps ctx rest))

/-- The types whose cases an action may name without a prefix. -/
def typesWithCases (returned announced : Term) : CommandElabM (Array Ident) := do
  let mut names : Array Name := #[]
  for type in [returned, announced] do
    if type.raw.isIdent then
      names := names.push (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo type)
  if let some returnedName := names[0]? then
    if let some refused := (← getEnv).find? (returnedName ++ `refused) then
      if let .forallE _ reason _ _ := refused.type then
        if let some reasonName := reason.getAppFn.constName? then
          names := names.push reasonName
  return names.map fun name => mkIdent (`_root_ ++ name)

/-- Run a definition with those cases in scope. -/
def OpenRules.define (current : OpenRules) (definition : TSyntax `command) : CommandElabM Unit := do
  if current.cases.isEmpty then
    elabCommand definition
  else
    elabCommand (← `(open $[$(current.cases)]* in $definition:command))

elab_rules : command
  | `(rules for $state : $stateType, handing back $returned, announcing $announced) => do
    if (openRules.getState (← getEnv)).isSome then
      throwError "the previous rules are still open: finish them with `end rules`"
    if state.getId == `before then throwErrorAt state "`before` names the entry model"
    let cases ← typesWithCases returned announced
    let owner ← getCurrNamespace
    let header ← getRef
    modifyEnv (openRules.setState ·
      (some { owner, header, state, stateType, returned, announced, cases }))

@[command_elab Lean.Parser.Command.eoi]
def checkRulesClosed : CommandElab := fun _ => do
  let env ← getEnv
  -- The extension is not initialized until this module is imported.
  unless (env.getModuleIdxFor? ``openRules).isSome do
    throwUnsupportedSyntax
  let some current := openRules.getState env
    | throwUnsupportedSyntax
  throwErrorAt current.header "missing `end rules`"

elab_rules : command
  | `($[$_:docComment]? whenever $condition, $steps*) => do
    let current ← getOpenRules "whenever"
    unless current.actions.isEmpty do
      throwError "a `whenever` goes before the actions it applies to"
    let mut announced ← announcement current.announced steps[0]!
    for step in steps[1:] do
      announced ← `($announced ++ $(← announcement current.announced step))
    let extra ← `(if $condition then $announced else [])
    modifyEnv (openRules.setState ·
      (some { current with whenevers := current.whenevers.push extra }))

elab_rules : command
  | `($[$doc:docComment]? action $name $params:reglurParam* $steps:reglur_step*) => do
    let current ← getOpenRules "action"
    let mut inputs : Array (Ident × Term) := #[]
    for param in params do
      match param with
      | `(reglurParam| ($names* : $type)) => inputs := inputs ++ names.map (·, type)
      | _ => throwUnsupportedSyntax
    let mut seen : NameSet := {}
    for (input, _) in inputs do
      checkBinding current.state input
      if seen.contains input.getId then throwErrorAt input "repeated action input `{input}`"
      seen := seen.insert input.getId
    let notes := mkIdent (← MonadQuotation.addMacroScope `announcedSoFar)
    let finish := mkIdent (← MonadQuotation.addMacroScope `onSuccess)
    let body ← expandSteps { current, notes, finish } steps.toList
    let mut result ← `(Reglur.Outcome $(current.stateType) $(current.returned) $(current.announced))
    let mut run ← `(let $notes:ident : List $(current.announced) := []; $body)
    for (input, type) in inputs.reverse do
      result ← `(($input : $type) → $result)
      run ← `(fun $input:ident => $run)
    -- Bind completion clauses outside the action inputs and local pattern bindings.
    if let some first := current.whenevers[0]? then
      let mut extra := first
      for more in current.whenevers[1:] do
        extra ← `($extra ++ $more)
      run ←
        `(let $finish:ident := fun ($(current.state):ident : $(current.stateType)) =>
            ($extra : List $(current.announced))
          $run)
    current.define
      (← `(
        set_option autoImplicit false in
        $[$doc:docComment]?
        def $name ($(current.state):ident : $(current.stateType)) : $result :=
          let $beforeIdent:ident := $(current.state)
          $run))
    modifyEnv (openRules.setState ·
      (some { current with actions := current.actions.push (name, inputs) }))

elab_rules : command
  | `($[$doc:docComment]? end rules) => do
    let current ← getOpenRules "end rules"
    if current.actions.isEmpty then
      throwError "there are no actions between `rules for ...` and `end rules`"
    modifyEnv (openRules.setState · none)
    let actionType := mkIdent `Action
    let cases ←
      current.actions.mapM fun (name, inputs) => do
        let binders ← inputs.mapM fun (input, type) => `(bracketedBinder| ($input : $type))
        `(Lean.Parser.Command.ctor| | $name:ident $binders*)
    elabCommand
      (← `(
        set_option autoImplicit false in
        $[$doc:docComment]?
        inductive $actionType where
          $cases*
        deriving Repr, DecidableEq, Inhabited))
    let namespaceName ← getCurrNamespace
    let alternatives ←
      current.actions.mapM fun (name, inputs) => do
        let constructor := mkIdent (`Action ++ name.getId)
        let function := mkCIdent (namespaceName ++ name.getId)
        let names := inputs.map (·.1)
        `(Lean.Parser.Term.matchAltExpr| | $constructor $names* => $function $(current.state) $names*)
    elabCommand
      (← `(
        /-- Carry out one action. -/
        def $(mkIdent `perform) ($(current.state):ident : $(current.stateType)) :
            $actionType → Reglur.Outcome $(current.stateType) $(current.returned) $(current.announced)
          $alternatives:matchAlt*))

end Reglur.Syntax
