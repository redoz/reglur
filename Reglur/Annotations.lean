import Lean

namespace Reglur
open Lean

-- A name map alone loses competing assignments when two imports are merged.
-- Lean delivers each module once, in dependency order. Keep the second use
-- of each role so a consumer can restrict the check to its own declarations.
private structure Assignments where
  roles : NameMap NameSet := {}
  conflicts : Array (Name × Name) := #[]
deriving Inhabited

private def Assignments.add (state : Assignments) (assignment : Name × Name) : Assignments :=
  let (role, name) := assignment
  let names := state.roles.getD role {}
  if names.contains name then {
    state with
    conflicts := state.conflicts.push assignment
  }
  else {
    state with
    roles := state.roles.insert role (names.insert name)
  }

private initialize assignments : SimplePersistentEnvExtension (Name × Name) Assignments ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Assignments.add
    addImportedFn := fun groups => groups.foldl (fun s group => group.foldl Assignments.add s) {}
  }

def assignAnnotation (role name : Name) : CoreM Unit := do
  let state := assignments.getState (← getEnv)
  if (state.roles.getD role {}).contains name then
    throwError "conflicting {role} annotations for `{name}`"
  modifyEnv (assignments.addEntry · (role, name))

def checkAnnotations (relevant : Name → Name → Bool) : CoreM Unit := do
  for (role, name) in (assignments.getState (← getEnv)).conflicts do
    if relevant role name then throwError "conflicting {role} annotations for `{name}`"

end Reglur
