import ReglurSpec.Domain

namespace ReglurSpec.Composition

chapter "Rulebook composition" where
  description := "A chapter belongs to the book that contains its namespace. Its parent is the closest enclosing chapter."

@[entity name]
structure ChapterDefinition where
  name : Lean.Name
  parent : Option Lean.Name
  title : String
deriving DecidableEq, Lean.ToJson, Lean.FromJson

/-- Read the actual table of contents rather than describing it twice. -/
def describe (chapters : List Reglur.Chapter) : List ChapterDefinition :=
  chapters.map fun c => ⟨c.name, c.parent, c.title⟩

/-- A chapter is inside the book. Its parent, if any, is the closest
enclosing chapter. A strict namespace prefix cannot form a cycle. -/
def wellFormed (root : Lean.Name) (chapters : List ChapterDefinition) : Bool :=
  let names := chapters.map (·.name)
  names.Nodup && chapters.all fun c =>
    let ancestors := names.filter fun n => n != c.name && n.isPrefixOf c.name
    c.name != root && root.isPrefixOf c.name && !c.title.trimAscii.isEmpty &&
      match c.parent with
      | none => ancestors.isEmpty
      | some parent => ancestors.contains parent && ancestors.all (·.isPrefixOf parent)

structure Assembly where
  root : Lean.Name
  declared : List ChapterDefinition

abbrev Contents := List ChapterDefinition

def Assembly.inScope (input : Assembly) : Contents :=
  input.declared.filter fun c => input.root != c.name && input.root.isPrefixOf c.name

@[transition "Assembly preserves every declared chapter title"]
def preservesTitles (before after : Contents) : Prop :=
  ∀ c ∈ before, ∃ entry ∈ after, entry.name = c.name ∧ entry.title = c.title

instance (before after : Contents) : Decidable (preservesTitles before after) := by
  unfold preservesTitles
  infer_instance

@[rule "Every chapter in scope appears under its declared title"]
def includeChapters (input : Assembly) (contents : Contents) : Prop :=
  preservesTitles input.inScope contents

@[rule "Every entry comes from a chapter in scope"]
def onlyDeclared (input : Assembly) (contents : Contents) : Prop :=
  ∀ entry ∈ contents, entry.name ∈ input.inScope.map (·.name)

/-- A chapter needs a nonblank title. A chapter with no enclosing chapter belongs directly to the book. -/
@[rule "Each chapter appears once, under its nearest enclosing chapter"]
def placeChapters (input : Assembly) (contents : Contents) : Prop :=
  wellFormed input.root contents

def assemblyRules := rules_for% [includeChapters, onlyDeclared, placeChapters]

-- Read the input before assembly, independently of the finished book.
open Lean in
elab "declared_chapters%" : term =>
  return toExpr (Reglur.Sugar.chapterExt.getState (← getEnv)).toList

end ReglurSpec.Composition
