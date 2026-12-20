import Lean
import Reglur.Definition
import Reglur.Handle
import Reglur.OwnName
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

def hasToJson (type : Expr) : MetaM Bool := do
  try
    return (← synthInstance? (← mkAppM ``Lean.ToJson #[type])).isSome
  catch _ =>
    return false

/-- The types of the parts a value of this type is made of, when it is a
structure or a choice between cases that the author declared. -/
def partsOf (type : Expr) : MetaM (Option (Name × Array Expr)) := do
  let type ← whnfR type
  let .const name _ := type.getAppFn | return none
  let some (.inductInfo info) := (← getEnv).find? name | return none
  let parameters := type.getAppArgs.extract 0 info.numParams
  let mut parts : Array Expr := #[]
  for constructor in info.ctors do
    let constructorType ← instantiateForall (← getConstInfo constructor).type parameters
    let fields ← forallTelescope constructorType fun fields _ =>
      fields.filterMapM fun field => do
        let fieldType ← inferType field
        return if fieldType.hasFVar then none else some fieldType
    parts := parts ++ fields
  return some (name, parts)

-- Lean's ordinary deriving handler assumes ToJson α, which does not supply
-- ToJson (F α). Reuse its JSON body with the fully applied target instead.
private def concreteEncoders (types : Array Expr) : CommandElabM Unit := do
  let members ← liftTermElabM <| types.mapM fun type => do
    let name := type.getAppFn.constName!
    let target ← typeAsWritten type
    let info ← getConstInfoInduct name
    let fnName ← mkFreshUserName `encode
    let value ← mkFreshUserName `item
    let ctx ← Deriving.mkContext ``ToJson "toJson" name
    let header : Deriving.Header := ⟨#[], #[], #[value], target⟩
    let body ← Deriving.FromToJson.mkToJsonBody {ctx with auxFunNames := #[fnName]} header type
    return (target, mkIdent fnName, mkIdent value, body, info.isRec)
  if let #[(target, _, value, body, false)] := members then
    elabCommand (← `(instance : Lean.ToJson $target := ⟨fun $value => $body⟩))
    return
  let functions ← members.mapM fun (target, fnId, value, body, _) => do
    let mut rhs := body
    for (other, encoder, _, _, _) in members do
      rhs ← `(letI : Lean.ToJson $other := ⟨$encoder⟩; $rhs)
    `(private partial def $fnId ($value : $target) : Lean.Json := $rhs)
  elabCommand (← `(mutual
    $functions:command*
  end))
  for (target, fnId, _, _, _) in members do
    elabCommand (← `(instance : Lean.ToJson $target := ⟨$fnId⟩))

-- Keep the standard container instances, but follow their items even when
-- that takes us back to a type declared outside the current mutual block.
private partial def encoderDependency (type : Expr) : MetaM (Option Expr) := do
  let type ← whnfR type
  if ← hasToJson type then return none
  if [``List, ``Array, ``Option].any type.getAppFn.isConstOf then
    return ← encoderDependency type.appArg!
  return some type

private def encoderGroups (root : Expr) : MetaM (List (List Expr)) := do
  let mut edges : Std.HashMap Expr (List Expr) := {}
  let some first ← encoderDependency root | return []
  let mut pending := [first]
  while let type :: rest := pending do
    pending := rest
    if edges.contains type then continue
    let some (_, parts) ← partsOf type | throwError "no JSON encoder for `{type}`"
    let children ← parts.toList.filterMapM encoderDependency
    edges := edges.insert type children
    pending := children ++ pending
  return SCC.scc [first] (edges.getD · [])

-- A conditional instance for Wrapper α may only resolve once the recursive
-- encoder for α is in scope. Never assume the instance being tested.
private def suppliedWith (type : Expr) : List Expr → MetaM Bool
  | [] => hasToJson type
  | other :: rest => do
    withLocalDecl `encoder .instImplicit (← mkAppM ``ToJson #[other]) fun _ =>
      suppliedWith type rest

/-- Supply the encoders of the parts first, closing each concrete cycle together. -/
def ensureToJson (type : Expr) : CommandElabM Unit := do
  for group in ← liftTermElabM (encoderGroups type) do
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

/-! ## Describing the types -/

/-- The types described so far: the name a driver knows each by, the type, and
its description. -/
abbrev DescribeM := StateRefT (Array (String × Expr × Json)) MetaM

/-- The name a driver knows a type by: `Coins`, or `PerResourceOfSlots` for
`PerResource Slots`. -/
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
        let ordinary ← forallTelescope kind fun params result => do
          return result.isSort && (← params.allM fun param => return (← inferType param).isSort)
        unless ordinary && info.numIndices == 0 do
          throwError "expected an unindexed type constructor taking types in `{type}`"
      else unless kind.isSort do
        throwError "value parameters are not supported in driver type `{type}`"
      label := label ++ (← labelOf argument)
  return label

partial def describe (type : Expr) : DescribeM Json := do
  let type ← whnfR type
  if type.isForall then
    throwError "a driver cannot be told about `{type}`: a function is not driver data"
  match type.getAppFnArgs with
  | (``Nat, #[]) => return Json.str "nat"
  | (``Int, #[]) => return Json.str "int"
  | (``String, #[]) => return Json.str "string"
  | (``Bool, #[]) => return Json.str "bool"
  | (``List, #[item]) | (``Array, #[item]) => return Json.mkObj [("list", ← describe item)]
  | (``Option, #[item]) =>
    if (← whnfR item).isAppOf ``Option then
      throwError "adjacent options in `{type}` both encode absence as null; use a named choice"
    return Json.mkObj [("option", ← describe item)]
  -- To a driver an own name is text: the runner has marked it by then.
  | (``Reglur.OwnName, #[_]) => return Json.str "string"
  | (``Reglur.Handle, #[kind]) =>
    let .lit (.strVal kindText) ← whnf kind
      | throwError "the kind of a handle must be written out as text, as in `Reglur.Handle \"booking\"`"
    return Json.mkObj [("handle", kindText)]
  | (name, arguments) =>
    let some (.inductInfo info) := (← getEnv).find? name
      | throwError "a driver cannot be told about `{type}`: it is not made of structures, \
          choices, lists, optional values, numbers, text and booleans"
    unless info.numIndices == 0 do
      throwError "indexed driver type `{type}` is not supported"
    let label ← labelOf type
    match (← get).find? (·.1 == label) with
    | some (_, known, _) =>
      unless ← isDefEq known type do
        throwError "two different types would both be called `{label}` in a driver"
    | none =>
      modify (·.push (label, type, Json.null))
      let parameters := arguments.extract 0 info.numParams
      let cases ← info.ctors.toArray.mapM fun constructor => do
        let constructorType ← instantiateForall (← getConstInfo constructor).type parameters
        let fields ← forallTelescope constructorType fun fields _ => fields.mapM fun field => do
          let declaration ← field.fvarId!.getDecl
          if declaration.userName.hasMacroScopes then
            throwError "every part of `{constructor}` needs a name, so that a driver can \
              tell them apart"
          let key : String := declaration.userName.getString!
          if key.endsWith "?" then
            throwError "the part `{declaration.userName}` of `{constructor}` has a name ending \
              in `?`, which Lean writes as JSON in a way of its own: name it without the `?`"
          return Json.mkObj [("name", key),
                             ("type", ← describe declaration.type)]
        return (constructor.getString!, fields)
      let description :=
        if isStructure (← getEnv) name then
          Json.mkObj [("record", Json.arr cases[0]!.2)]
        else
          Json.mkObj [("choice", Json.arr (cases.map fun (caseName, fields) =>
            Json.mkObj [("name", caseName), ("fields", Json.arr fields)]))]
      modify fun described => described.map fun entry =>
        if entry.1 == label then (label, type, description) else entry
    return Json.mkObj [("ref", label)]

/-- The model an observer watches and what it sees, read from its type. -/
def observerTypes (observer : Name) : MetaM (Name × Expr) := do
  let (``Reglur.Observer, #[model, view]) :=
      (← whnfR (← getConstInfo observer).type).getAppFnArgs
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
private def checkFinite (definitions : Array (String × Expr × Json)) : MetaM Unit := do
  let mut pending : Array (String × Array (Array String)) := definitions.map fun (name, _, entry) =>
    let groups : Array Json := match entry.getObjVal? "record" with
      | .ok fields => #[fields]
      | .error _ => ((entry.getObjValD "choice").getArr?.toOption.getD #[]).map
          (fun c => Json.getObjValD c "fields")
    (name, groups.map fun group =>
      (group.getArr?.toOption.getD #[]).filterMap fun f =>
        ((f.getObjValD "type").getObjValAs? String "ref").toOption)
  let mut known : Std.HashSet String := {}
  while !pending.isEmpty do
    let (ready, rest) := pending.partition fun (_, alternatives) =>
      alternatives.any fun deps => deps.all known.contains
    if ready.isEmpty then
      let missing := rest.toList.filterMap fun (name, cases) =>
        if cases.isEmpty then none else some name
      if missing.isEmpty then break
      throwError "no finite value for driver types: {String.intercalate ", " missing}"
    for (name, _) in ready do known := known.insert name
    pending := rest

/-- The whole vocabulary of a rulebook, as JSON. -/
def describeRulebook (title : String) (declared : Declared) (observers : Array Name) :
    MetaM Json := do
  let (returned, announced) ← outcomeTypes declared
  let work : DescribeM Json := do
    let actionLabel := declared.action.getString!
    discard <| describe (mkConst declared.action)
    let some (_, _, actionDescription) := (← get).find? (·.1 == actionLabel)
      | throwError "`{declared.action}` could not be described"
    modify (·.filter (·.1 != actionLabel))
    let .ok (.arr actionCases) := actionDescription.getObjVal? "choice"
      | throwError "`{declared.action}` is not a choice between actions"
    let actions := actionCases.map fun (entry : Json) =>
      let name := entry.getObjValD "name"
      let step := Json.mkObj [("name", name), ("inputs", entry.getObjValD "fields")]
      if declared.steps.any (fun t => t.isFixture && name == .str t.short.getString!) then
        step.setObjVal! "fixture" true
      else step
    let returnedType ← describe returned
    let announcedType ← if (← whnfR announced).isConstOf ``Reglur.Silent then pure Json.null
      else describe announced
    let mut observerDescriptions := #[]
    let mut codes := #[]
    let mut displays := #[]
    for observer in observers do
      let (_, view) ← observerTypes observer
      let shown ← whnf (← mkAppM ``Reglur.Observer.name #[mkConst observer])
      let .lit (.strVal shownName) := shown
        | throwError "the name of the observer `{observer}` must be written out as text"
      if shownName.trimAscii.isEmpty then throwError "an observer needs a nonblank display name"
      if codes.contains observer.getString! then throwError "duplicate observer name `{observer.getString!}`"
      if displays.contains shownName then throwError "duplicate observer display name {repr shownName}"
      codes := codes.push observer.getString!
      displays := displays.push shownName
      let slow ← whnf (← mkAppM ``Reglur.Observer.slow #[mkConst observer])
      unless slow.isConstOf ``Bool.true || slow.isConstOf ``Bool.false do
        throwError "the slow flag of `{observer}` must reduce to true or false"
      let viewType ← describe view
      let .ok viewLabel := viewType.getObjValAs? String "ref"
        | throwError "what the observer `{observer}` sees must be a structure"
      let some (_, _, viewDescription) := (← get).find? (·.1 == viewLabel)
        | throwError "what the observer `{observer}` sees could not be described"
      if (viewDescription.getObjVal? "record").toOption.isNone then
        throwError "what the observer `{observer}` sees must be a structure"
      observerDescriptions := observerDescriptions.push (Json.mkObj [
        ("name", observer.getString!), ("shownAs", shownName),
        ("slow", slow.isConstOf ``Bool.true), ("view", viewType)])
    checkFinite (← get)
    let types := Json.mkObj ((← get).toList.map fun (label, _, description) => (label, description))
    return Json.mkObj [
      ("reglur", (1 : Nat)), ("rulebook", title), ("actions", Json.arr actions),
      ("returned", returnedType), ("announced", announcedType),
      ("observers", Json.arr observerDescriptions), ("types", types)]
  let vocabulary ← work.run' #[]
  return vocabulary.setObjVal! "fingerprint" (toString (hash vocabulary.compress))

end Reglur.Sugar
