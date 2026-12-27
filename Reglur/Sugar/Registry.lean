import Reglur.Annotations
import Reglur.StepKind

/-!
# What the sugar remembers

`declare_actions` pairs request structures with their model handlers and
gathers combined actions and fixtures. `declare_rulebook` adds observers
and scenarios.
-/

namespace Reglur.Sugar

open Lean

/--
One piece of an action's title: words to show as they are, or the name of
an input whose value goes there.
-/
inductive TitlePiece where
  | words (text : String)
  | input (name : Name)
deriving Inhabited, Repr, BEq

/--
Split a title such as `"restock slot {slot} with {count} items"` into its
pieces.
-/
def titlePieces (title : String) : Except String (Array TitlePiece) := do
  let mut pieces : Array TitlePiece := #[]
  let mut words := ""
  let mut input : Option String := none
  for character in title.toList do
    match character, input with
    | '{', none =>
      unless words.isEmpty do
        pieces := pieces.push (.words words)
      words := ""
      input := some ""
    | '{', some _ =>
      throw "a `{` inside `{...}`"
    | '}', some name =>
      if name.isEmpty then throw "an empty `{}`"
      pieces := pieces.push (.input (Name.mkSimple name))
      input := none
    | '}', none => throw "a `}` with no `{` before it"
    | other, some name => input := some (name.push other)
    | other, none => words := words.push other
  if input.isSome then throw "a `{` that is never closed"
  unless words.isEmpty do
    pieces := pieces.push (.words words)
  return pieces

/-- One scenario step. Actions and events share the same handler machinery. -/
structure TaggedAction where
  declaration : Name
  short : Name
  inputs : List Name
  requestCtor : Option Name
  title : Option String
  kind : StepKind
deriving Inhabited

def TaggedAction.isFixture (step : TaggedAction) := step.kind == .fixture

/-- All steps in declaration order. -/
initialize actionExt : SimplePersistentEnvExtension TaggedAction (Array TaggedAction) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun imported => imported.flatten
  }

-- Keep all bindings so conflicting handlers in separate imports are visible.
initialize handlerExt : SimplePersistentEnvExtension (Name × Name) (Array (Name × Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun imported => imported.flatten
  }

/-- The observers tagged `@[observer]`, in the order they were written. -/
initialize observerExt : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun imported => imported.flatten
  }

structure TaggedScenario where
  name : Name
  model : Name
  title : String
  /-- Present when the author supplied the metadata in a `Scenario.Example`. -/
  illustrates : Option (Array Name)

initialize scenarioExt : SimplePersistentEnvExtension TaggedScenario (Array TaggedScenario) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun imported => imported.flatten
  }

/-- What `declare_actions` made for one model. -/
structure Declared where
  steps : Array TaggedAction
  model : Name -- the type of the model
  action : Name -- the type with one case for each action
  perform : Name -- the function that carries an action out
  start : Name -- the model every scenario starts from
deriving Inhabited

initialize declaredExt : SimplePersistentEnvExtension Declared (Array Declared) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun imported => imported.flatten
  }

/-- The names of a rule's inputs, the model first. -/
def inputNames : Expr → List Name
  | .forallE name _ rest _ => name :: inputNames rest
  | .mdata _ inner => inputNames inner
  | _ => []

/--
`@[action]`, or `@[action "restock slot {slot} with {count} items"]` to say
how the action reads in a report. Each `{...}` names one of the rule's inputs.
-/
syntax (name := action) "action" (ppSpace str)? : attr
syntax (name := event) &"event" (ppSpace str)? : attr
syntax (name := fixture) &"fixture" (ppSpace str)? : attr

-- Lean's String.decapitalize handles ASCII only. Preserve the rest of the
-- declaration literally, including characters requiring Lean quotation.
private def lowerInitials : Std.HashMap Char String := Id.run do
  let mut table : Std.HashMap Char String := {}
  for row in (include_str "../../unicode/identifiers.txt").splitOn "\n" do
    let [first, last, _, _, _, lower] := row.trimAscii.toString.splitOn " "
      | continue
    if lower == "0" then continue
    for n in [first.toNat!:last.toNat! + 1] do
      let chars :=
        match lower.splitOn "," with
        | [delta] => [Char.ofNat (Int.ofNat n + delta.toInt!).toNat]
        | values => values.map fun v => Char.ofNat v.toNat!
      table := table.insert (Char.ofNat n) (String.ofList chars)
  return table

private def requestName (name : String) : Name :=
  match name.toList with
  | c :: rest => Name.mkSimple (lowerInitials.getD c (String.singleton c) ++ String.ofList rest)
  | [] => Name.anonymous

private def registerStep (purpose : StepKind) (rule : Name) (stx : Syntax) (kind : AttributeKind)
    : CoreM Unit := do
  unless kind == .global do
    throwError "scenario steps cannot be local or scoped"
  if (handlerExt.getState (← getEnv)).any (·.2 == rule) then
    throwError "a handler cannot also be a scenario step"
  if let some previous := (actionExt.getState (← getEnv)).find? (·.declaration == rule) then
    if previous.kind != purpose then
      if previous.kind == .event || purpose == .event then
        throwError "`{rule}` cannot be both an event and another kind of step"
      throwError "`{rule}` cannot be both an action and a fixture"
    throwError "`{rule}` is already registered as a step"
  let title :=
    match stx with
    | `(attr| action $title:str) => some title.getString
    | `(attr| event $title:str) => some title.getString
    | `(attr| fixture $title:str) => some title.getString
    | _ => none
  let info ← getConstInfo rule
  let (short, inputs, requestCtor) ←
    match info with
    | .inductInfo ind => do
      if purpose == .fixture then throwError "a fixture needs a setup function"
      unless isStructure (← getEnv) rule && ind.numParams == 0 && ind.levelParams.isEmpty do
        throwError "an {purpose.label} declaration needs a structure without parameters"
      let ctor := ind.ctors.head!
      pure (requestName rule.getString!, inputNames (← getConstInfo ctor).type, some ctor)
    | _ => pure (Name.mkSimple rule.getString!, (inputNames info.type).drop 1, none)
  if let some title := title then
    match titlePieces title with
    | .error problem => throwError "the title {repr title} has {problem}"
    | .ok pieces =>
      for piece in pieces do
        if let .input name := piece then
          unless inputs.contains name do
            throwError "the title mentions `{name}`, which is not an input of this rule: \
              its inputs are {inputs}"
  assignAnnotation `step rule
  modifyEnv (actionExt.addEntry · {
    declaration := rule
    short
    inputs
    requestCtor
    title
    kind := purpose
  })

initialize
  registerBuiltinAttribute {
    name := `action
    descr := "an action's request structure, or its model function in the combined form"
    applicationTime := .afterCompilation
    add := registerStep .action
  }

initialize
  registerBuiltinAttribute {
    name := `event
    descr := "an occurrence without a requester, handled by the model"
    applicationTime := .afterCompilation
    add := registerStep .event
  }

initialize
  registerBuiltinAttribute {
    name := `handler
    descr := "the model function for an action's request structure"
    applicationTime := .afterCompilation
    add := fun handler _ kind => do
      unless kind == .global do
        throwError "`@[handler]` cannot be local or scoped"
      let .defnInfo info ← getConstInfo handler
        | throwError "a handler must be a definition"
      let .forallE _ _ (.forallE _ (.const request _) _ .default) .default := info.type
        | throwError "a handler takes the model and an `@[action]` request or `@[event]` occurrence"
      let steps := actionExt.getState (← getEnv)
      unless steps.any (fun s => s.declaration == request && s.requestCtor.isSome) do
        throwError "`{request}` must be a structure tagged `@[action]` or `@[event]`"
      if steps.any (·.declaration == handler) then
        throwError "a handler cannot also be a scenario step"
      if let some (_, other) := (handlerExt.getState (← getEnv)).find? (·.1 == request) then
        throwError "`{request}` already has a handler: `{other}`"
      assignAnnotation `step handler
      assignAnnotation `handler request
      modifyEnv (handlerExt.addEntry · (request, handler))
  }

initialize
  registerBuiltinAttribute {
    name := `fixture
    descr := "scenario setup implemented in the model and by the driver"
    applicationTime := .afterCompilation
    add := registerStep .fixture
  }

initialize
  registerBuiltinAttribute {
    name := `observer
    descr := "someone who sees part of the model from outside; `declare_rulebook` gathers them"
    add := fun observer _ kind => do
      unless kind == .global do
        throwError "`@[observer]` cannot be local or scoped"
      assignAnnotation `observer observer
      modifyEnv (observerExt.addEntry · observer)
  }

end Reglur.Sugar
