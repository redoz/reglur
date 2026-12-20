import ReglurSpec.Domain
import Fixtures.Harbor.Book

namespace ReglurSpec.Composition

chapter "Rulebook composition" where
  description := "Write chapter \"Title\" inside a namespace, optionally followed by where description := \"...\". Declare it once. Reopen its namespace in other files to add material. Lean imports determine what is available. The qualified namespace identifies the chapter, not its title or source file."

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

structure Imports where
  paths : List (List Lean.Name)
  localDeclarations : List Lean.Name

@[rule "Include a shared dependency once, at its first occurrence, before declarations that depend on it"]
def visible (input : Imports) (declarations : List Lean.Name) : Prop :=
  declarations = input.paths.flatten.eraseDups ++ input.localDeclarations

run_meta do
  let files := [
    ("Registry", include_str "../Fixtures/Harbor/Registry.lean"),
    ("Sailing", include_str "../Fixtures/Harbor/Sailing.lean"),
    ("Return", include_str "../Fixtures/Harbor/Return.lean"),
    ("Actions", include_str "../Fixtures/Harbor/Actions.lean"),
    ("Departures", include_str "../Fixtures/Harbor/Departures.lean"),
    ("Arrivals", include_str "../Fixtures/Harbor/Arrivals.lean"),
    ("Review", include_str "../Fixtures/Harbor/Review.lean"),
    ("Book", include_str "../Fixtures/Harbor/Book.lean")]
  let examples := files.map fun (name, source) =>
    s!"Fixtures/Harbor/{name}.lean\n\n```lean\n{source.trimAscii}\n```"
  Lean.addDocStringCore ``visible ("Visit Lean imports from left to right, dependencies first. Each path here lists the declarations reached through one direct import. Preserve declaration order within each module. Two paths to the same module bring in one copy of its annotations. Two distinct modules declaring the same chapter in the book are an error, even with identical titles. Distinct chapter names may share a title. Reopening a namespace adds declarations without repeating chapter.\n\n" ++
    "Lean inspection: given an environment env, Reglur.Sugar.chapterExt.getState env returns the visible array of chapters before assembly. Reglur.Sugar.declaredExt.getState env returns the visible action sets. An action set names its model, action, perform and start declarations, and lists its steps in constructor order. Each step records the original declaration, short name, ordered input names, requestCtor for a separate request, optional title and isFixture flag.\n\n" ++
    "Reglur.Domain.registry.getState env returns a Lean.NameMap keyed by qualified declaration name. Its cases are value, entity key, relationship source target perSource perTarget, lifecycle field and domain collections. Use qualified projection names for keys and fields. Each collection records field, entity and key in snapshot field order. Each direction has lower : Nat and upper : Option Nat. To reproduce the domain used in the validation scenarios, traverse this map in Lean NameMap order, prepend each entity and relationship to its respective list, and use the final component of the identity projection for the field name.\n\n" ++
    String.intercalate "\n\n" examples)

example : visible ⟨[[`Registry,`Sailing],[`Registry,`Return]], [`Actions]⟩
    [`Registry,`Sailing,`Return,`Actions] := by unfold visible; decide

inductive Role where
  | requirement | proof | domain | scenario | illustration | observer | step | handler
deriving DecidableEq

structure Annotation where
  role : Role
  declaration : Lean.Name
deriving DecidableEq

def firstConflict (assignments : List Annotation) : Option Annotation := Id.run do
  let mut seen := []
  for assignment in assignments do
    if seen.contains assignment then return some assignment
    seen := assignment :: seen
  return none

@[rule "One annotation per role and declaration. Reject the first repeated assignment, even when both titles agree."]
def competing (visibleAssignments : List Annotation) (problem : Option Annotation) : Prop :=
  problem = firstConflict visibleAssignments

run_meta do
  let modules := [("Base", include_str "../cleanroom/declarations/Toll/Base.lean"),
                  ("East", include_str "../cleanroom/declarations/Toll/East.lean"),
                  ("West", include_str "../cleanroom/declarations/Toll/West.lean"),
                  ("Book", include_str "../cleanroom/declarations/Toll/Book.lean")]
  Lean.addDocStringCore ``competing ("A global Lean attribute can describe a declaration imported from another module. Identify the declaration by its resolved Lean name. Its chapter follows that name, never the module or namespace that added the annotation. One shared import contributes once. Two independent assignments conflict even if the annotations are identical. Neither branch overrides the other.\n\n" ++
    "Check visible duplicates at the later attribute. Independent branches may each compile. At their first joint use check only the relevant assignments, in dependency-first import order. Report the role and qualified declaration of the first repeat at the consuming command. For rules_for% and laws_for% check each selected name at its identifier before using its annotation. The requirement role covers rule, invariant and transition together. A proof has its own role. Domain annotations share another role.\n\n" ++
    "At declare_actions check visible step assignments before signatures. Action, fixture and handler compete on the function they annotate. Also allow only one handler per request. At declare_rulebook check field names first. Next check requirements, proofs and domain annotations under the book namespace. Then check scenario, illustration and observer assignments selected for this model, even outside the namespace. A scenario and its illustrates list occupy different roles. Repeated targets inside one list do not constitute a second assignment.\n\n" ++
    "Toll: both roads import Base. Charges owns the rule, proof and scenario. West can register the theorem because it already concludes paid. At assembly inspect the conclusions again: East has also tagged charged, so the proof links to paid and charged in that order. Reversing the imports does not change those links. Adding attribute [transition \"Unchanged\"] Toll.Charges.charged to West instead creates a requirement conflict at declare_rulebook.\n\n" ++
    String.intercalate "\n\n" (modules.map fun (name, source) =>
      s!"Toll/{name}.lean\n\n```lean\n{source.trimAscii}\n```"))

/-- Resolve owners when assembling the book, including for declarations written before their chapter or its parent. A declaration at book level is shared. A helper namespace does not create a chapter. Ownership affects where an item appears, never whether a requirement applies. -/
@[rule "Assign each declaration to its nearest enclosing chapter, or to the whole book if there is none"]
def ownership (input : Contents × Lean.Name) (owner : Option Lean.Name) : Prop :=
  let candidates := (input.1.map (·.name)).filter fun n => n != input.2 && n.isPrefixOf input.2
  match owner with
  | none => candidates = []
  | some name => name ∈ candidates ∧ ∀ ancestor ∈ candidates, ancestor.isPrefixOf name

/-- Inspect the direct Lean references of actions, observers, scenarios, domain declarations (including constructors), rules and laws. Map the referenced declarations to their owners. Do not follow references transitively. An evidence link does not itself add a chapter dependency. In Harbor, Review proves a Registry invariant but has no outgoing chapter reference. -/
@[rule "List distinct references to other chapters in Lean name order. Omit shared and same-chapter references."]
def references (input : Lean.Name × List (Option Lean.Name)) (listed : List Lean.Name) : Prop :=
  listed = ((input.2.filterMap id).filter (· != input.1)).eraseDups.mergeSort Lean.Name.lt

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

private def harbor := Harbor.rulebook
#guard harbor.chapters.map (·.name) ==
  [`Harbor.Registry,`Harbor.Review,`Harbor.Voyages,`Harbor.Voyages.Outbound]
#guard harbor.chapters.map (·.references) == [[],[],[`Harbor.Registry],[`Harbor.Registry]]
#guard harbor.chapters[3]?.bind (·.parent) == some `Harbor.Voyages
#guard harbor.ownerOf ``Harbor.Voyages.Outbound.Policy.startsAlongside == some `Harbor.Voyages.Outbound
#guard harbor.ownerOf ``Harbor.Voyages.arrive == some `Harbor.Voyages
#guard harbor.scripts.map (·.name) == ["One departure per voyage","A return keeps the berth"]
#guard harbor.rulesBreakLaws.isEmpty

-- Read the input before assembly, independently of the finished book.
open Lean in
elab "declared_chapters%" : term =>
  return toExpr (Reglur.Sugar.chapterExt.getState (← getEnv)).toList

end ReglurSpec.Composition
