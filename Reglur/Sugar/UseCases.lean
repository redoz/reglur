import Reglur.Definition
import Reglur.Sugar.Registry
import Lean

/-!
Read the requester with arbitrary constructor arguments, never a sample
value. A role that still depends on those arguments is not a fixed role.
-/
namespace Reglur.Sugar

open Lean Meta

private def fixedRole (people : Expr) (ctor : Name) : MetaM (Option String) := do
  forallTelescope (← getConstInfo ctor).type fun args _ => do
    let action := mkAppN (mkConst ctor) args
    let requester ← whnf (← mkAppM ``Participants.requester #[people, action])
    let_expr Option.some _ participant := requester
      | return none
    let .lit (.strVal role) ← whnf (← mkAppM ``Participant.role #[participant])
      | return none
    return if role.trimAscii.isEmpty then none else some role

def attachRequesterRoles (catalog : Json) (participants : Expr) : MetaM Json := do
  let_expr Option.some _ people := ← whnf participants
    | return catalog
  let_expr Participants action _ := ← whnf (← inferType people)
    | return catalog
  let some actionType := action.constName?
    | return catalog
  let some declared := (declaredExt.getState (← getEnv)).find? (·.action == actionType)
    | return catalog
  let .arr entries := catalog
    | return catalog
  let entries ←
    entries.mapM fun entry => do
      unless entry.getObjValD "kind" == .str "action" do
        return entry
      let .str id := entry.getObjValD "id"
        | return entry
      let some step := declared.steps.find? (·.declaration.toString == id)
        | return entry
      let some role ← fixedRole people (actionType ++ step.short)
        | return entry
      return entry.setObjVal! "requesterRole" role
  return .arr entries

end Reglur.Sugar
