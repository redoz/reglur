import Reglur.Annotations

namespace Reglur.Sugar

open Lean

inductive LawKind where
  | invariant
  | transition
deriving Inhabited, BEq

structure TaggedLaw where
  title : String
  kind : LawKind
deriving Inhabited

private def registry {α : Type} (id : Name)
    : IO (SimplePersistentEnvExtension (Name × α) (NameMap α)) :=
  registerSimplePersistentEnvExtension {
    name := id
    addEntryFn := fun entries (name, value) => entries.insert name value
    addImportedFn := fun imports =>
      imports.foldl
        (fun entries group => group.foldl (fun acc (name, value) => acc.insert name value) entries)
        {}
  }

initialize ruleExt : SimplePersistentEnvExtension (Name × String) (NameMap String) ←
  registry decl_name%
initialize lawExt : SimplePersistentEnvExtension (Name × TaggedLaw) (NameMap TaggedLaw) ←
  registry decl_name%

def requirement (env : Environment) (name : Name) : Bool :=
  (ruleExt.getState env).contains name || (lawExt.getState env).contains name

end Reglur.Sugar
