import Lean

/-!
# What the sugar remembers

The attributes `@[action]` and `@[observer]` only write a name down. The
commands that come later read the names back: `declare_actions` gathers the
actions, and `declare_rulebook` gathers the observers and the scenarios.
-/

namespace Reglur.Sugar

open Lean

/-- One piece of an action's title: words to show as they are, or the name of
an input whose value goes there. -/
inductive TitlePiece where
  | words (text : String)
  | input (name : Name)
deriving Inhabited, Repr, BEq

/-- Split a title such as `"restock slot {slot} with {count} items"` into its
pieces. -/
def titlePieces (title : String) : Except String (Array TitlePiece) := do
  let mut pieces : Array TitlePiece := #[]
  let mut words := ""
  let mut input : Option String := none
  for character in title.toList do
    match character, input with
    | '{', none =>
      unless words.isEmpty do pieces := pieces.push (.words words)
      words := ""
      input := some ""
    | '{', some _ => throw "a `{` inside `{...}`"
    | '}', some name =>
      if name.isEmpty then throw "an empty `{}`"
      pieces := pieces.push (.input name.toName)
      input := none
    | '}', none => throw "a `}` with no `{` before it"
    | other, some name => input := some (name.push other)
    | other, none => words := words.push other
  if input.isSome then throw "a `{` that is never closed"
  unless words.isEmpty do pieces := pieces.push (.words words)
  return pieces

/-- A rule tagged `@[action]`, with the title it was given, if any. -/
structure TaggedAction where
  rule  : Name
  title : Option String
deriving Inhabited

/-- The rules tagged `@[action]`, in the order they were written. -/
initialize actionExt : SimplePersistentEnvExtension TaggedAction (Array TaggedAction) ←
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

/-- The scenarios tagged `@[scenario "..."]`, each with its title, in the order
they were written. -/
initialize scenarioExt : SimplePersistentEnvExtension (Name × String) (Array (Name × String)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun imported => imported.flatten
  }

/-- What `declare_actions` made for one world. -/
structure Declared where
  world   : Name   -- the type of the world
  action  : Name   -- the type with one case for each action
  perform : Name   -- the function that carries an action out
  start   : Name   -- the world every scenario starts from
deriving Inhabited

initialize declaredExt : SimplePersistentEnvExtension Declared (Array Declared) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun imported => imported.flatten
  }

/-- The names of a rule's inputs, the world first. -/
def inputNames : Expr → List Name
  | .forallE name _ rest _ => name :: inputNames rest
  | .mdata _ inner => inputNames inner
  | _ => []

/-- `@[action]`, or `@[action "restock slot {slot} with {count} items"]` to say
how the action reads in a report. Each `{...}` names one of the rule's inputs. -/
syntax (name := action) "action" (ppSpace str)? : attr

initialize registerBuiltinAttribute {
  name := `action
  descr := "a rule that says what one action does to the world, with how it reads in a report; \
    `declare_actions` gathers them"
  add := fun rule stx kind => do
    unless kind == .global do
      throwError "`@[action]` cannot be local or scoped"
    let title := match stx with
      | `(attr| action $title:str) => some title.getString
      | _ => none
    if let some title := title then
      let inputs := (inputNames (← getConstInfo rule).type).drop 1
      match titlePieces title with
      | .error problem => throwError "the title {repr title} has {problem}"
      | .ok pieces =>
        for piece in pieces do
          if let .input name := piece then
            unless inputs.contains name do
              throwError "the title mentions `{name}`, which is not an input of this rule: \
                its inputs are {inputs}"
    modifyEnv (actionExt.addEntry · { rule := rule, title := title })
}

initialize registerBuiltinAttribute {
  name := `observer
  descr := "someone who sees part of the world from outside; `declare_rulebook` gathers them"
  add := fun observer _ kind => do
    unless kind == .global do
      throwError "`@[observer]` cannot be local or scoped"
    modifyEnv (observerExt.addEntry · observer)
}

end Reglur.Sugar
