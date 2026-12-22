import ReglurSpec.Domain
import Fixtures.Harbor.Book

namespace ReglurSpec.Composition

chapter "Rulebook composition" where
  description := "Inside a namespace, write chapter \"Title\". You can add where description := \"...\" after the title. Declare the chapter only once. To add material in other files, reopen its namespace. Lean imports determine which declarations are available. The qualified namespace identifies the chapter. Neither the title nor the source file determines its identity."

/-- A chapter groups declarations about one subject. The qualified namespace identifies it,
so two chapters can have the same title. The nearest enclosing chapter is its parent.
Reopening the namespace adds material to the same chapter. -/
@[entity name]
structure ChapterDefinition where
  name : Lean.Name
  parent : Option Lean.Name
  title : String
deriving DecidableEq, Lean.ToJson, Lean.FromJson

/-- Read the chapter definitions directly from the table of contents. -/
def describe (chapters : List Reglur.Chapter) : List ChapterDefinition :=
  chapters.map fun c => ⟨c.name, c.parent, c.title⟩

/-- Each chapter belongs to the book. If another chapter encloses it, the nearest enclosing chapter is its parent.
Strict namespace prefixes cannot form a cycle. -/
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

@[rule "Reglur must include each shared dependency once, at its first occurrence before any dependent declarations."]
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
  Lean.addDocStringCore ``visible ("Visit Lean imports from left to right, dependencies first. Each path lists the declarations that one direct import makes available. Preserve declaration order within each module. If two paths reach the same module, include its annotations once. If two modules declare the same chapter in the book, report an error even if the titles match. Distinct chapter names can share a title. To add declarations, reopen the namespace without repeating chapter.\n\n" ++
    "For a Lean environment env, Reglur.Sugar.chapterExt.getState env returns the array of chapters visible before assembly. Reglur.Sugar.declaredExt.getState env returns the visible action sets. An action set names its model, action, perform and start declarations. It lists steps in constructor order. Each step records the original declaration, short name, ordered input names, optional title and kind: action, event or fixture. For a separate request, the step also records requestCtor.\n\n" ++
    "Reglur.Domain.registry.getState env returns a Lean.NameMap keyed by qualified declaration name. Its cases are value, entity key, relationship source target perSource perTarget, lifecycle field and domain collections. Use qualified projection names for keys and fields. Collections follow snapshot field order. Each collection records field, entity and key. Each direction has lower : Nat and upper : Option Nat. To reproduce the domain in the validation scenarios, traverse the map in Lean NameMap order. Prepend each entity to the entity list. Prepend each relationship to the relationship list. For the field name, use the final component of the identity projection.\n\n" ++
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

@[rule "For each declaration, Reglur must reject the first repeated role assignment even if the titles match."]
def competing (visibleAssignments : List Annotation) (problem : Option Annotation) : Prop :=
  problem = firstConflict visibleAssignments

run_meta do
  let modules := [("Base", include_str "../cleanroom/declarations/Toll/Base.lean"),
                  ("East", include_str "../cleanroom/declarations/Toll/East.lean"),
                  ("West", include_str "../cleanroom/declarations/Toll/West.lean"),
                  ("Book", include_str "../cleanroom/declarations/Toll/Book.lean")]
  Lean.addDocStringCore ``competing ("A global Lean attribute can describe a declaration from another module. Identify the declaration by its resolved Lean name. That name determines its chapter. The module or namespace that adds the annotation does not affect ownership. Count a shared import once. Two independent assignments conflict even if the annotations are identical. Neither branch overrides the other.\n\n" ++
    "If a duplicate is visible, check it at the later attribute. Independent branches can each compile. At their first joint use, check only the relevant assignments in import order, dependencies first. At the consuming command, report the role and qualified declaration name of the first repeat. For rules_for% and laws_for%, check each selected name at its identifier before using its annotation. The requirement role covers rule, invariant and transition. A proof has its own role. Domain annotations share another role.\n\n" ++
    "At declare_actions, check visible step assignments before signatures. Action, fixture and handler compete for the same role on the function they annotate. Allow only one handler per request. At declare_rulebook, check field names first. Next, check requirements, proofs and domain annotations under the book namespace. Then check scenario, illustration and observer assignments for this model, even outside the namespace. A scenario and its illustrates list occupy different roles. Repeated targets within one list do not count as a second assignment.\n\n" ++
    "In Toll, both roads import Base. Charges owns the rule, proof and scenario. West can register the theorem because it already concludes paid. At assembly, inspect the conclusions again. East has also tagged charged, so the proof links to paid and charged in that order. Reversing the imports does not change those links. Adding attribute [transition \"Unchanged\"] Toll.Charges.charged to West instead creates a requirement conflict at declare_rulebook.\n\n" ++
    String.intercalate "\n\n" (modules.map fun (name, source) =>
      s!"Toll/{name}.lean\n\n```lean\n{source.trimAscii}\n```"))

/-- At assembly, resolve ownership even for declarations that precede their chapter or its parent. All chapters share book-level declarations. A helper namespace does not create a chapter. Ownership determines where an item appears. It does not affect whether a requirement applies. -/
@[rule "The nearest enclosing chapter owns each declaration. If no chapter encloses it, the book owns it."]
def ownership (input : Contents × Lean.Name) (owner : Option Lean.Name) : Prop :=
  let candidates := (input.1.map (·.name)).filter fun n => n != input.2 && n.isPrefixOf input.2
  match owner with
  | none => candidates = []
  | some name => name ∈ candidates ∧ ∀ ancestor ∈ candidates, ancestor.isPrefixOf name

/-- Inspect the direct Lean references of actions, observers, scenarios, domain declarations (including constructors), rules and laws. Map the referenced declarations to their owners. Do not follow references transitively. An evidence link alone does not add a chapter dependency. In Harbor, Review proves a Registry invariant but has no outgoing chapter reference. -/
@[rule "Reglur must list each referenced chapter once in Lean name order. It must omit shared and same-chapter references."]
def references (input : Lean.Name × List (Option Lean.Name)) (listed : List Lean.Name) : Prop :=
  listed = ((input.2.filterMap id).filter (· != input.1)).eraseDups.mergeSort Lean.Name.lt

@[transition "Assembly must preserve every declared chapter title."]
def preservesTitles (before after : Contents) : Prop :=
  ∀ c ∈ before, ∃ entry ∈ after, entry.name = c.name ∧ entry.title = c.title

instance (before after : Contents) : Decidable (preservesTitles before after) := by
  unfold preservesTitles
  infer_instance

@[rule "Every chapter in scope must appear under its declared title."]
def includeChapters (input : Assembly) (contents : Contents) : Prop :=
  preservesTitles input.inScope contents

@[rule "Every entry must come from a chapter in scope."]
def onlyDeclared (input : Assembly) (contents : Contents) : Prop :=
  ∀ entry ∈ contents, entry.name ∈ input.inScope.map (·.name)

/-- Each chapter must have a nonblank title. If no chapter encloses it, the chapter belongs directly to the book. -/
@[rule "Each chapter must appear once under its nearest enclosing chapter or, if none exists, directly under the book."]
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
