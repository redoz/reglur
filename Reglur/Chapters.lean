import Lean

namespace Reglur

open Lean

/-- A chapter is identified by its namespace. Its title is for readers. -/
structure Chapter where
  name : Name
  title : String
  description : String := ""
  parent : Option Name := none
  references : List Name := []
deriving Inhabited, Repr, ToExpr

/--
A declaration belongs to its nearest enclosing chapter. A chapter's
own name therefore gives its parent. No parent means the book itself.
-/
def Chapter.ownerOf (chapters : List Chapter) (decl : Name) : Option Name :=
  chapters.foldl
    (fun best c =>
      if c.name != decl && c.name.isPrefixOf decl && best.all (·.isPrefixOf c.name) then
        some c.name
      else
        best)
    none

namespace Sugar

open Elab Command

initialize chapterExt : SimplePersistentEnvExtension Chapter (Array Chapter) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun imported => imported.flatten
  }

syntax (name := declareChapter) "chapter " str (" where" &"description" " := " str)? : command

elab_rules : command
  | `(command| chapter $title:str $[where description := $description:str]?) => do
    let name ← getCurrNamespace
    if name.isAnonymous then throwError "declare a chapter inside a namespace"
    if title.getString.trimAscii.isEmpty then throwErrorAt title "a chapter needs a title"
    if (chapterExt.getState (← getEnv)).any (·.name == name) then
      throwError "chapter `{name}` is already declared; reopen its namespace to add to it"
    modifyEnv (chapterExt.addEntry · {
      name
      title := title.getString
      description := description.map (·.getString) |>.getD ""
    })

/--
Assemble after imports, so neither the order of the imports nor the
order of the declarations decides the hierarchy.
-/
def chaptersFor (env : Environment) (root : Name) (members : Array Name)
    : CommandElabM (List Chapter) := do
  let chapters :=
    ((chapterExt.getState env).filter fun c =>
      root.isPrefixOf c.name && root != c.name).toList.mergeSort (fun a b => Name.lt a.name b.name)
  let names := chapters.map (·.name)
  unless names.eraseDups.length == names.length do
    throwError "two imported modules declare the same chapter under `{root}`"
  chapters.mapM fun c => do
    let mut refs := #[]
    for member in members do
      unless Chapter.ownerOf chapters member == some c.name do
        continue
      let info ← getConstInfo member
      let declarations :=
        match info with
        | .inductInfo i => member :: i.ctors
        | _ => [member]
      for decl in declarations do
        for used in (← getConstInfo decl).getUsedConstantsAsSet do
          if let some other := Chapter.ownerOf chapters used then
            if other != c.name && ! refs.contains other then refs := refs.push other
    return {
      c with
      parent := Chapter.ownerOf chapters c.name
      references := refs.toList.mergeSort Name.lt
    }

end Sugar
end Reglur
