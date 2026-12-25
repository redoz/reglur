import Lean
import Reglur.Definition
import Reglur.Handle
import Reglur.OwnName
import Reglur.Vocabulary
import Reglur.Sugar.Registry
import Reglur.Sugar.Actions

/-!
# A rulebook's vocabulary, for the tools that write drivers

A driver never learns the rules. It learns the vocabulary: which actions there
are and what they take, what can be handed back and announced, and what each
observer sees. This file works that out from a rulebook's types and writes it
as JSON. `docs/vocabulary.md` describes the result.

It also derives `Lean.ToJson` for the types involved that lack it, so that the
author does not have to.
-/

namespace Reglur.Sugar

open Lean Elab Command Meta

/-! ## Deriving what is missing -/

private def hasCodec (codec : Name) (type : Expr) : MetaM Bool := do
  try
    return (← synthInstance? (← mkAppM codec #[type])).isSome
  catch _ =>
    return false

/--
The types of the parts a value of this type is made of, when it is a
structure or a choice between cases that the author declared.
-/
def partsOf (type : Expr) : MetaM (Option (Name × Array Expr)) := do
  let type ← whnfR type
  let .const name _ := type.getAppFn
    | return none
  let some (.inductInfo info) := (← getEnv).find? name
    | return none
  let parameters := type.getAppArgs.extract 0 info.numParams
  let mut parts : Array Expr := #[]
  for constructor in info.ctors do
    let constructorType ← instantiateForall (← getConstInfo constructor).type parameters
    let fields ←
      forallTelescope constructorType fun fields _ =>
        fields.filterMapM fun field => do
          let fieldType ← inferType field
          return if fieldType.hasFVar then none else some fieldType
    parts := parts ++ fields
  return some (name, parts)

-- Lean's ordinary deriving handler assumes ToJson α, which does not supply
-- ToJson (F α). Reuse its JSON body with the fully applied target instead.
private def concreteEncoders (types : Array Expr) : CommandElabM Unit := do
  let members ←
    liftTermElabM <| types.mapM fun type => do
      let name := type.getAppFn.constName!
      let target ← typeAsWritten type
      let info ← getConstInfoInduct name
      let fnName ← mkFreshUserName `encode
      let value ← mkFreshUserName `item
      let ctx ← Deriving.mkContext ``ToJson "toJson" name
      let header : Deriving.Header := ⟨#[], #[], #[value], target⟩
      let body ← Deriving.FromToJson.mkToJsonBody { ctx with auxFunNames := #[fnName] } header type
      return (target, mkIdent fnName, mkIdent value, body, info.isRec)
  if let #[(target, _, value, body, false)] := members then
    elabCommand (← `(instance : Lean.ToJson $target := ⟨fun $value => $body⟩))
    return
  let functions ←
    members.mapM fun (target, fnId, value, body, _) => do
      let mut rhs := body
      for (other, encoder, _, _, _) in members do
        rhs ← `(letI : Lean.ToJson $other := ⟨$encoder⟩; $rhs)
      `(private partial def $fnId ($value : $target) : Lean.Json := $rhs)
  elabCommand
    (← `(mutual
        $functions:command*
      end))
  for (target, fnId, _, _, _) in members do
    elabCommand (← `(instance : Lean.ToJson $target := ⟨$fnId⟩))

-- Keep the standard container instances, but follow their items even when
-- that takes us back to a type declared outside the current mutual block.
private partial def dependency (codec : Name) (type : Expr) : MetaM (Option Expr) := do
  let type ← whnfR type
  if ← hasCodec codec type then return none
  if [``List, ``Array, ``Option].any type.getAppFn.isConstOf then
    return ← dependency codec type.appArg!
  return some type

private def codecGroups (codec : Name) (root : Expr) : MetaM (List (List Expr)) := do
  let mut edges : Std.HashMap Expr (List Expr) := {}
  let some first ← dependency codec root
    | return []
  let mut pending := [first]
  while let type :: rest := pending do
    pending := rest
    if edges.contains type then continue
    let some (_, parts) ← partsOf type
      | throwError "no JSON encoder for `{type}`"
    let children ← parts.toList.filterMapM (dependency codec)
    edges := edges.insert type children
    pending := children ++ pending
  return SCC.scc [first] (edges.getD · [])

-- A conditional instance for Wrapper α may only resolve once the recursive
-- encoder for α is in scope. Never assume the instance being tested.
private def suppliedWith (type : Expr) : List Expr → MetaM Bool
  | [] => hasCodec ``ToJson type
  | other :: rest => do
    withLocalDecl `encoder .instImplicit (← mkAppM ``ToJson #[other]) fun _ =>
      suppliedWith type rest

/-- Supply the encoders of the parts first, closing each concrete cycle together. -/
def ensureToJson (type : Expr) : CommandElabM Unit := do
  for group in ← liftTermElabM (codecGroups ``ToJson type) do
    let mut needed := group
    for member in group do
      let others := needed.erase member
      if ← liftTermElabM (suppliedWith member others) then needed := others
    if needed.isEmpty then continue
    if let [t] := needed then
      let name := t.getAppFn.constName!
      if !t.isApp && (← getConstInfoInduct name).all.length == 1 then
        elabCommand (← `(deriving instance Lean.ToJson for $(mkCIdent name)))
        continue
    concreteEncoders needed.toArray

/--
A custom or higher-kinded input can supply its own inverse. Never make
the ability to replay a prerequisite for running a book.
-/
def actionDecoder (type : Expr) : CommandElabM Term := do
  let groups ← liftTermElabM (codecGroups ``FromJson type)
  for group in groups do
    let [t] := group
      | return ← `(none)
    let name := t.getAppFn.constName!
    if t.isApp || (← getConstInfoInduct name).all.length != 1 then return ← `(none)
    elabCommand (← `(deriving instance Lean.FromJson for $(mkCIdent name)))
  `(some Lean.fromJson?)

/-! ## Describing the types -/

structure DescribedType where
  label : String
  type : Expr
  definition : Option Vocabulary.Definition := none

abbrev DescribeM := StateRefT (Array DescribedType) MetaM

/--
The name a driver knows a type by: `Coins`, or `PerResourceOfSlots` for
`PerResource Slots`.
-/
partial def labelOf (type : Expr) : MetaM String := do
  let type ← whnfR type
  let .const name _ := type.getAppFn
    | throwError "a driver cannot be told about `{type}`"
  let mut label := name.getString!
  let arguments := type.getAppArgs
  unless arguments.isEmpty do
    label := label ++ "Of"
    for argument in arguments do
      let kind ← whnfR (← inferType argument)
      if kind.isForall then
        let head := (← whnfR argument).getAppFn
        let some (.inductInfo info) := (← getEnv).find? (head.constName?.getD .anonymous)
          | throwError "expected a named type constructor in `{type}`"
        let ordinary ←
          forallTelescope kind fun params result => do
            return result.isSort && (← params.allM fun param => return (← inferType param).isSort)
        unless ordinary && info.numIndices == 0 do
          throwError "expected an unindexed type constructor taking types in `{type}`"
      else
        unless kind.isSort do
          throwError "value parameters are not supported in driver type `{type}`"
      label := label ++ (← labelOf argument)
  return label

partial def describe (type : Expr) : DescribeM Vocabulary.ValueType := do
  let type ← whnfR type
  if type.isForall then
    throwError "a driver cannot be told about `{type}`: a function is not driver data"
  match type.getAppFnArgs with
  | (``Nat, #[]) => return .nat
  | (``Int, #[]) => return .int
  | (``String, #[]) => return .string
  | (``Bool, #[]) => return .bool
  | (``List, #[item]) | (``Array, #[item]) => return .list (← describe item)
  | (``Option, #[item]) =>
    if (← whnfR item).isAppOf ``Option then
      throwError "adjacent options in `{type}` both encode absence as null; use a named choice"
    return .option (← describe item)
  -- To a driver an own name is text: the runner has marked it by then.
  | (``Reglur.OwnName, #[_]) =>
    return .string
  | (``Reglur.Handle, #[kind]) =>
    let .lit (.strVal kindText) ← whnf kind
      | throwError
          "the kind of a handle must be written out as text, as in `Reglur.Handle \"booking\"`"
    return .handle kindText
  | (name, arguments) =>
    let some (.inductInfo info) := (← getEnv).find? name
      | throwError "a driver cannot be told about `{type}`: it is not made of structures, \
          choices, lists, optional values, numbers, text and booleans"
    unless info.numIndices == 0 do
      throwError "indexed driver type `{type}` is not supported"
    let label ← labelOf type
    match (← get).find? (·.label == label) with
    | some known =>
      unless ← isDefEq known.type type do
        throwError "two different types would both be called `{label}` in a driver"
    | none =>
      -- Reserve the name before descending into recursive fields.
      modify (·.push { label, type })
      let parameters := arguments.extract 0 info.numParams
      let cases ←
        info.ctors.toArray.mapM fun constructor => do
          let constructorType ← instantiateForall (← getConstInfo constructor).type parameters
          let fields ←
            forallTelescope constructorType fun fields _ =>
              fields.mapM fun field => do
                let declaration ← field.fvarId!.getDecl
                if declaration.userName.hasMacroScopes then
                  throwError "every part of `{constructor}` needs a name, so that a driver can \
                    tell them apart"
                let key : String := declaration.userName.getString!
                if key.endsWith "?" then
                  throwError "the part `{declaration.userName}` of `{constructor}` has a name \
                    ending \
                    in `?`, which Lean writes as JSON in a way of its own: name it without the `?`"
                return Vocabulary.Field.mk key (← describe declaration.type)
          return Vocabulary.Constructor.mk constructor.getString! fields
      let definition : Vocabulary.Definition ←
        if isStructure (← getEnv) name then do
          let #[record] := cases
            | throwError "expected one constructor for `{name}`"
          pure (.record record.fields)
        else
          pure (.choice cases)
      modify fun described =>
        described.map fun entry =>
          if entry.label == label then { entry with definition := some definition } else entry
    return .ref label

/-- The model an observer watches and what it sees, read from its type. -/
def observerTypes (observer : Name) : MetaM (Name × Expr) := do
  let (``Reglur.Observer, #[model, view]) := (← whnfR (← getConstInfo observer).type).getAppFnArgs
    | throwError "`@[observer]` goes on a definition of type `Reglur.Observer Model View`"
  let .const modelName _ := model
    | throwError "the model the observer `{observer}` watches has no name"
  return (modelName, view)

/-- What an action hands back and what it announces, read from `perform`. -/
def outcomeTypes (declared : Declared) : MetaM (Expr × Expr) := do
  forallTelescope (← getConstInfo declared.perform).type fun _ result => do
    let (``Reglur.Outcome, #[_, returned, announced]) := (← whnfR result).getAppFnArgs
      | throwError "`{declared.perform}` does not give back a `Reglur.Outcome`"
    return (returned, announced)

-- Only direct references require a value before their enclosing record or case
-- can be constructed. Lists and options already have [] and none.
private def checkFinite (definitions : Array (String × Vocabulary.Definition)) : MetaM Unit := do
  let mut pending := definitions.map fun (name, entry) => (name, entry.dependencies)
  let mut known : Std.HashSet String := {}
  while !pending.isEmpty do
    let (ready, rest) :=
      pending.partition fun (_, alternatives) =>
        alternatives.any fun deps => deps.all known.contains
    if ready.isEmpty then
      let missing :=
        rest.toList.filterMap fun (name, cases) => if cases.isEmpty then none else some name
      if missing.isEmpty then break
      throwError "no finite value for driver types: {String.intercalate ", " missing}"
    for (name, _) in ready do
      known := known.insert name
    pending := rest

private def describeActions (declared : Declared) : DescribeM (Array Vocabulary.Action) := do
  let label := declared.action.getString!
  discard <| describe (mkConst declared.action)
  let some action := (← get).find? (·.label == label)
    | throwError "`{declared.action}` could not be described"
  modify (·.filter (·.label != label))
  let some (.choice cases) := action.definition
    | throwError "`{declared.action}` is not a choice between actions"
  return cases.map fun entry =>
    let fixture :=
      declared.steps.any fun step => step.isFixture && step.short.getString! == entry.name
    { name := entry.name, inputs := entry.fields, fixture }

private def describeObservers (observers : Array Name) : DescribeM (Array Vocabulary.Observer) := do
  let mut views : Array Vocabulary.Observer := #[]
  for observer in observers do
    let (_, view) ← observerTypes observer
    let name := observer.getString!
    let shown ← whnf (← mkAppM ``Reglur.Observer.name #[mkConst observer])
    let .lit (.strVal shownAs) := shown
      | throwError "the name of the observer `{observer}` must be written out as text"
    if shownAs.trimAscii.isEmpty then throwError "an observer needs a nonblank display name"
    if views.any (·.name == name) then throwError "duplicate observer name `{name}`"
    if views.any (·.shownAs == shownAs) then
      throwError "duplicate observer display name {repr shownAs}"
    let slow ← whnf (← mkAppM ``Reglur.Observer.slow #[mkConst observer])
    unless slow.isConstOf ``Bool.true || slow.isConstOf ``Bool.false do
      throwError "the slow flag of `{observer}` must reduce to true or false"
    let .ref label ← describe view
      | throwError "what the observer `{observer}` sees must be a structure"
    let some entry := (← get).find? (·.label == label)
      | throwError "what the observer `{observer}` sees could not be described"
    let some (.record _) := entry.definition
      | throwError "what the observer `{observer}` sees must be a structure"
    views := views.push { name, shownAs, slow := slow.isConstOf ``Bool.true, view := label }
  return views

def describeRulebook (title : String) (declared : Declared) (observers : Array Name)
    : MetaM Json := do
  let (response, notice) ← outcomeTypes declared
  let work : DescribeM Vocabulary.Contract := do
    let actions ← describeActions declared
    let returned ← describe response
    let announced ←
      if (← whnfR notice).isConstOf ``Reglur.Silent then
        pure none
      else
        some <$> describe notice
    let views ← describeObservers observers
    let types ←
      (← get).mapM fun entry => do
        let some definition := entry.definition
          | throwError "incomplete driver type `{entry.label}`"
        return (entry.label, definition)
    checkFinite types
    return { rulebook := title, actions, returned, announced, observers := views, types }
  return toJson (← work.run' #[])

end Reglur.Sugar
