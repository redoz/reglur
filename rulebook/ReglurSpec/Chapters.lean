import ReglurSpec.Domain

namespace ReglurSpec.Composition

chapter "Rulebook composition" where
  description := "How declarations belong to a book and its chapters."

@[entity name]
structure ChapterDefinition where
  name : Lean.Name
  parent : Option Lean.Name
  title : String
deriving DecidableEq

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

@[rule "Every chapter in scope appears under its declared title"]
def includeChapters (input : Assembly) (contents : Contents) : Prop :=
  ∀ c ∈ input.inScope, ∃ entry ∈ contents, entry.name = c.name ∧ entry.title = c.title

@[rule "Every entry comes from a chapter in scope"]
def onlyDeclared (input : Assembly) (contents : Contents) : Prop :=
  ∀ entry ∈ contents, entry.name ∈ input.inScope.map (·.name)

@[rule "Each chapter appears once, under its nearest enclosing chapter"]
def placeChapters (input : Assembly) (contents : Contents) : Prop :=
  wellFormed input.root contents

def assemblyRules := rules_for% [includeChapters, onlyDeclared, placeChapters]

-- Read the input before assembly, independently of the finished book.
open Lean in
elab "declared_chapters%" : term =>
  return toExpr (Reglur.Sugar.chapterExt.getState (← getEnv)).toList

end ReglurSpec.Composition
