import Lean
import Reglur.Seen
import Reglur.Observer
import Reglur.Requirements

/-!
# Rules as requirements on an answer

The input can include the state before an action. The answer can include
the state afterwards. A rule need only constrain the part it cares about.
-/

namespace Reglur

/-- What a single action handed back and what the observer saw afterwards. -/
structure Effect (View Returned : Type) where
  returned : Returned
  after : View
deriving Repr, DecidableEq

structure Rule (Input Answer : Type) where
  name : Lean.Name
  title : String
  permits : Input → Answer → Bool

structure Rules (Input Answer : Type) where
  requirements : List (Rule Input Answer)

inductive Resolution (Answer : Type) where
  | conflict
  | unique (answer : Answer)
  | ambiguous
deriving DecidableEq, Repr

namespace Rules

variable {Input Answer : Type}

def empty : Rules Input Answer := ⟨[]⟩

def permits (rules : Rules Input Answer) (input : Input) (answer : Answer) : Bool :=
  rules.requirements.all fun r => r.permits input answer

/--
Resolve among the given alternatives. The caller supplies the complete
set of possible answers for the decision being specified.
-/
def resolve
    [DecidableEq Answer] (rules : Rules Input Answer) (input : Input) (answers : List Answer)
    : Resolution Answer :=
  match (answers.filter (rules.permits input)).eraseDups with
  | [] => .conflict
  | [answer] => .unique answer
  | _ => .ambiguous

/--
The decoder selects the steps this decision applies to and reads the
actual input and answer. Each requirement gets its own failure report.
-/
def laws (rules : Rules Input Answer) (observe : Seen → Except String (Option (Input × Answer)))
    : List Law :=
  rules.requirements.map fun r =>
    Law.fromDeclaration r.name
      (Law.ofCheck r.title fun seen => do
        let some (input, answer) ← observe seen
          | return none
        return some (r.permits input answer))

/-- Check only single requests. A group has no separate after-view for its members. -/
def onSingle
    {Action : Type} [Lean.FromJson Action]
    (rules : Rules Input Answer) (observe : Action → Seen → Except String (Option (Input × Answer)))
    : List Law :=
  (rules.laws fun seen => do
    let some json := seen.action
      | return none
    observe (← Lean.fromJson? json) seen).map Law.forAction

def onEffect
    {Model View Action Returned : Type}
    [Lean.FromJson View] [Lean.FromJson Action] [Lean.FromJson Returned]
    (rules : Rules Input (Effect View Returned)) (observer : Observer Model View)
    (select : Action → Seen → Except String (Option Input))
    : List Law :=
  rules.onSingle fun action seen => do
    let some input ← select action seen
      | return none
    return some (input, ⟨← Lean.fromJson? seen.returned, ← observer.readView seen.after⟩)

/-- Select the request's inputs without consulting any earlier observation. -/
def onRequest
    {Model View Action Returned : Type}
    [Lean.FromJson View] [Lean.FromJson Action] [Lean.FromJson Returned]
    (rules : Rules Input (Effect View Returned)) (observer : Observer Model View)
    (select : Action → Option Input)
    : List Law :=
  rules.onEffect observer fun action _ => pure (select action)

/-- Select an action using the preceding observation. -/
def onAction
    {Model View Action Returned : Type}
    [Lean.FromJson View] [Lean.FromJson Action] [Lean.FromJson Returned]
    (rules : Rules Input (Effect View Returned)) (observer : Observer Model View)
    (select : Action → View → Option Input)
    : List Law :=
  rules.onEffect observer fun action seen => do
    return select action (← observer.readView seen.before)

/-- Replies follow request order. The entire group shares one resulting observation. -/
def onGroup
    {Model View Action Returned : Type}
    [Lean.FromJson View] [Lean.FromJson Action] [Lean.FromJson Returned]
    (rules : Rules Input Answer) (observer : Observer Model View)
    (select : List Action → View → Option Input) (answer : List Returned → View → Answer)
    : List Law :=
  (rules.laws fun seen => do
    if seen.action.isSome || seen.group.isEmpty then return none
    let requests ← seen.group.mapM Lean.fromJson?
    let some input := select requests (← observer.readView seen.before)
      | return none
    let replies : List Returned ← Lean.fromJson? seen.returned
    unless replies.length == requests.length do
      throw "expected one reply per simultaneous request"
    return some (input, answer replies (← observer.readView seen.after))).map Law.forGroup

end Rules

namespace Sugar

open Lean Elab Term Meta

syntax (name := rule) &"rule" str : attr

initialize
  registerBuiltinAttribute {
    name := `rule
    descr := "a requirement on a possible answer to a given input"
    applicationTime := .afterCompilation
    add := fun name stx kind => do
      unless kind == .global do
        throwError "`@[rule]` cannot be local or scoped"
      let `(attr| rule $title:str) := stx
        | throwError "expected a rule title"
      if title.getString.trimAscii.isEmpty then throwError "a rule needs a title"
      if requirement (← getEnv) name then throwError "`{name}` is already tagged as a requirement"
      let .defnInfo info ← getConstInfo name
        | throwError "a rule must be a definition"
      let .forallE _ _ (.forallE _ answer (.sort .zero) .default) .default := info.type
        | throwError "a rule must take an input and a possible answer and return Prop"
      if answer.hasLooseBVars || !info.levelParams.isEmpty then
        throwError "a rule needs fixed input and answer types"
      assignAnnotation `requirement name
      modifyEnv (ruleExt.addEntry · (name, title.getString))
  }

/-- Compile the explicitly chosen propositions into decidable checks. -/
elab "rules_for% " "[" ids:ident,+ "]" : term => do
  let mut entries := #[]
  let mut names := #[]
  for id in ids.getElems do
    let name ← resolveGlobalConstNoOverload id
    withRef id <| checkAnnotations fun role n => role == `requirement && n == name
    let some title := (ruleExt.getState (← getEnv)).find? name
      | throwErrorAt id "`{name}` must be tagged `@[rule \"...\"]`"
    if names.contains name then throwErrorAt id "`{name}` is already in this decision"
    names := names.push name
    let info ← getConstInfo name
    let entry ←
      forallTelescope info.type fun args _ => do
        let prop := mkAppN (Lean.mkConst name) args
        let some body ← unfoldDefinition? prop
          | throwErrorAt id "cannot unfold `{name}`"
        let check ← mkLambdaFVars args (← withRef id <| mkDecide body)
        mkAppM ``Rule.mk #[toExpr name, toExpr title, check]
    if let some first := entries[0]? then
      unless ← isDefEq (← inferType first) (← inferType entry) do
        throwErrorAt id "every rule in a decision needs the same input and answer types"
    entries := entries.push entry
  let items ← mkListLit (← inferType entries[0]!) entries.toList
  mkAppM ``Rules.mk #[items]

end Sugar
end Reglur
