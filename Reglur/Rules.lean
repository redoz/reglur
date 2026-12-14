import Lean
import Reglur.Seen

/-!
# Rules as requirements on an answer

The input can include the state before an action. The answer can include
the state afterwards. A rule need only constrain the part it cares about.
-/

namespace Reglur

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

/-- Resolve among the given alternatives. The caller supplies the complete
set of possible answers for the decision being specified. -/
def resolve [DecidableEq Answer] (rules : Rules Input Answer) (input : Input)
    (answers : List Answer) : Resolution Answer :=
  match (answers.filter (rules.permits input)).eraseDups with
  | [] => .conflict
  | [answer] => .unique answer
  | _ => .ambiguous

/-- The decoder selects the steps this decision applies to and reads the
actual input and answer. Each requirement gets its own failure report. -/
def laws (rules : Rules Input Answer)
    (observe : Seen → Except String (Option (Input × Answer))) : List Law :=
  rules.requirements.map fun r => (r.title, fun seen => do
    let some (input, answer) ← observe seen | return none
    return some (r.permits input answer))

end Rules

namespace Sugar

open Lean Elab Term Meta

initialize ruleExt : SimplePersistentEnvExtension (Name × String) (NameMap String) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun entries (name, title) => entries.insert name title
    addImportedFn := fun imports => imports.foldl (fun entries group =>
      group.foldl (fun acc (name, title) => acc.insert name title) entries) {}
  }

syntax (name := rule) &"rule" str : attr

initialize registerBuiltinAttribute {
  name := `rule
  descr := "a requirement on a possible answer to a given input"
  applicationTime := .afterCompilation
  add := fun name stx kind => do
    unless kind == .global do throwError "`@[rule]` cannot be local or scoped"
    let `(attr| rule $title:str) := stx | throwError "expected a rule title"
    if title.getString.trimAscii.isEmpty then throwError "a rule needs a title"
    let .defnInfo info ← getConstInfo name | throwError "a rule must be a definition"
    let .forallE _ _ (.forallE _ answer (.sort .zero) .default) .default := info.type
      | throwError "a rule must take an input and a possible answer and return Prop"
    if answer.hasLooseBVars || !info.levelParams.isEmpty then
      throwError "a rule needs fixed input and answer types"
    modifyEnv (ruleExt.addEntry · (name, title.getString))
}

/-- Compile the explicitly chosen propositions into decidable checks. -/
elab "rules_for% " "[" ids:ident,+ "]" : term => do
  let mut entries := #[]
  let mut names := #[]
  for id in ids.getElems do
    let name ← resolveGlobalConstNoOverload id
    let some title := (ruleExt.getState (← getEnv)).find? name
      | throwErrorAt id "`{name}` must be tagged `@[rule \"...\"]`"
    if names.contains name then throwErrorAt id "`{name}` is already in this decision"
    names := names.push name
    let info ← getConstInfo name
    let entry ← forallTelescope info.type fun args _ => do
      let prop := mkAppN (Lean.mkConst name) args
      let some body ← unfoldDefinition? prop | throwErrorAt id "cannot unfold `{name}`"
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
