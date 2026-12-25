import Reglur.Domain

/-!
# The lifecycle of an entity

The graph says which steps are possible. An action's rules say when to take
one. An observation can also leave the state as it was.
-/

namespace Reglur

structure Lifecycle (State : Type) where
  initial : State
  terminal : List State
  transitions : List (State × State)

namespace Lifecycle

variable {State : Type}

def Allows (life : Lifecycle State) (before after : State) : Prop :=
  (before, after) ∈ life.transitions

instance [DecidableEq State] (life : Lifecycle State) (before after : State)
    : Decidable (life.Allows before after) := by
  unfold Allows
  infer_instance

/--
Observations of one entity from creation, including every state change.
The history may end before the entity reaches a terminal state.
-/
def ValidHistory (life : Lifecycle State) (history : List State) : Prop :=
  history.head? = some life.initial
    ∧ ∀ pair ∈ history.zip history.tail, pair.1 = pair.2 ∨ life.Allows pair.1 pair.2

instance [DecidableEq State] (life : Lifecycle State) (history : List State)
    : Decidable (life.ValidHistory history) := by
  unfold ValidHistory
  infer_instance

end Lifecycle

namespace Domain

open Lean Meta

syntax (name := lifecycle) &"lifecycle" ident : attr

private def readList (xs : Expr) : MetaM (Array Expr) := do
  let mut rest := xs
  let mut items := #[]
  repeat
    let node ← whnf rest
    if node.isAppOf ``List.nil then return items
    unless node.isAppOfArity ``List.cons 3 do
      throwError "expected a list that can be read at build time, got `{node}`"
    items := items.push node.appFn!.appArg!
    rest := node.appArg!
  return items

def checkedGraph (name state : Name) : MetaM (Lifecycle Name) := do
  let .inductInfo info ← getConstInfo state
    | throwError "`{state}` must be an enumeration"
  for ctor in info.ctors do
    unless (← getConstInfo ctor).type == mkConst state do
      throwError "lifecycle states must be an enumeration; `{ctor}` takes arguments"
  let readState : Expr → MetaM Name := fun term => do
    let .const ctor _ ← whnf term
      | throwError "expected a state known at build time, got `{term}`"
    unless info.ctors.contains ctor do
      throwError "`{ctor}` is not a state of `{state}`"
    return ctor
  let graph := mkConst name
  let initial ← readState (← mkAppM ``Lifecycle.initial #[graph])
  let terminal ← (← readList (← mkAppM ``Lifecycle.terminal #[graph])).mapM readState
  let mut edges := #[]
  for pair in ← readList (← mkAppM ``Lifecycle.transitions #[graph]) do
    let source ← readState (← mkAppM ``Prod.fst #[pair])
    let target ← readState (← mkAppM ``Prod.snd #[pair])
    if terminal.contains source then
      throwError "terminal state `{source}` has a transition to `{target}`"
    edges := edges.push (source, target)
  -- Follow every edge out of each newly reached state, including in cycles.
  let mut reached := #[initial]
  let mut i := 0
  while i < reached.size do
    let source := reached[i]!
    for (fromState, toState) in edges do
      if fromState == source && ! reached.contains toState then
        reached := reached.push toState
    i := i + 1
  for ctor in info.ctors do
    unless reached.contains ctor do
      throwError "`{ctor}` is unreachable from `{initial}`"
    unless terminal.contains ctor || edges.any (·.1 == ctor) do
      throwError "`{ctor}` needs an outgoing transition or must be marked terminal"
  return ⟨initial, terminal.toList, edges.toList⟩

initialize
  registerBuiltinAttribute {
    name := `lifecycle
    descr := "the permitted transitions of an entity's state field"
    applicationTime := .afterCompilation
    add := fun name stx kind => do
      let `(attr| lifecycle $id:ident) := stx
        | throwError "expected an entity field"
      let field ← resolveGlobalConstNoOverload id
      let entity := field.getPrefix
      let env ← getEnv
      let some (.entity _) := lookup env entity
        | throwError "`{field}` must be a field of an entity"
      unless (getStructureFields env entity).contains (.mkSimple field.getString!) do
        throwError "`{field}` is not a field of `{entity}`"
      let .app (.const ``Lifecycle _) (.const state _) := (← getConstInfo name).type
        | throwError "`{name}` must have type `Reglur.Lifecycle` of an enumeration"
      unless (← getConstInfo field).type.bindingBody! == mkConst state do
        throwError "`{field}` must have type `{state}` for this lifecycle"
      discard <| (checkedGraph name state).run'
      record name kind (.lifecycle field)
  }

end Domain
end Reglur
