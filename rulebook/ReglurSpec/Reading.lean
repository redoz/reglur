import ReglurSpec.Validation
import Courses

namespace ReglurSpec.Publication

structure GeneratorBuild where
  packageVersion : String
  leanVersion : String
  checkout : Option (String × Bool)

/--
Use the short Git SHA of the Reglur checkout that built the generator. Use seven characters unless Git needs more to identify the commit. Do not use the repository of the rulebook author.
If the source has no Git revision, omit the SHA and dirty flag. Staged, unstaged and untracked changes make the checkout dirty. Ignore files that Git ignores.
In print, centre the generator credit in small type in every page footer.
-/
@[rule "The generator version must identify the Lean version, available Reglur commit and any local changes in SemVer build metadata."]
def generatorMetadata (build : GeneratorBuild) (version : String) : Prop :=
  version
    = build.packageVersion ++ "+lean." ++ build.leanVersion
      ++ match build.checkout with
        | none => ""
        | some (sha, dirty) => ".sha." ++ sha ++ if dirty then ".dirty" else ""

inductive Layer where
  | visual
  | definitions
  | lean
deriving DecidableEq

structure ReadingItem where
  declaration : String
  diagram : Bool
  explanation : Bool
  statement : Bool
  opened : Layer

/--
Show the diagram or table first. Let readers open the definition beneath it, then
inspect the checked Lean without replacing the definition. When no diagram applies,
start with the explanation. Keep Lean behind a separate disclosure even for a statement
without a generated reading. Each disclosure must work offline without scripts.

The scenario table already shows the written steps. Show the author's note, if any,
above the table. Give readers direct access to the source without repeating the steps.
-/
@[rule "Show the visual first. Keep it visible when readers inspect the definition and the checked Lean."]
def readingLayers (item : ReadingItem) (shown : List (Layer × String)) : Prop :=
  shown
    = (if item.diagram then [(.visual, item.declaration)] else [])
      ++ (if item.explanation && (!item.diagram || item.opened != .visual) then
            [(.definitions, item.declaration)]
          else
            [])
      ++ (if item.statement && item.opened == .lean then [(.lean, item.declaration)] else [])

#guard (rules_for% [readingLayers]).permits ⟨"book", true, true, true, .visual⟩ [(.visual, "book")]
#guard (rules_for% [readingLayers]).permits ⟨"book", true, true, true, .definitions⟩
  [(.visual, "book"), (.definitions, "book")]
#guard (rules_for% [readingLayers]).permits ⟨"book", true, true, true, .lean⟩
  [(.visual, "book"), (.definitions, "book"), (.lean, "book")]
#guard (rules_for% [readingLayers]).permits ⟨"book", false, true, true, .visual⟩
  [(.definitions, "book")]
#guard ! (rules_for% [readingLayers]).permits ⟨"book", true, true, true, .lean⟩ [(.lean, "book")]
#guard (rules_for% [readingLayers]).permits ⟨"S01", true, false, true, .lean⟩
  [(.visual, "S01"), (.lean, "S01")]
#guard ! (rules_for% [readingLayers]).permits ⟨"S01", true, false, true, .lean⟩
  [(.visual, "S01"), (.definitions, "S01"), (.lean, "S01")]

inductive DisclosureChange where
  | expand
  | collapse
deriving DecidableEq

/--
Start with the main sections open and the reference sections closed.
Keep the heading visible when the section is closed. Following a link
opens the section containing its destination. Closing and reopening a
section preserves the reader’s choices within it.
-/
@[rule "In the HTML book, each numbered heading must let the reader open and close its section independently, even offline without scripts."]
def sectionDisclosures (titles : List String) (controls : List (String × Bool)) : Prop :=
  controls = titles.map fun title => (title, ! ["Rules", "Laws", "Checks", "Proofs"].contains title)

#guard (rules_for% [sectionDisclosures]).permits ["Actions", "Rules"]
  [("Actions", true), ("Rules", false)]
#guard ! (rules_for% [sectionDisclosures]).permits ["Actions", "Rules"] [("Rules", false)]

/--
Use the same chevron for sections, explanations, steps, and inline
definitions in the rulebook and audit.
-/
@[rule "A disclosure chevron must point down when the content is hidden and up when it is visible."]
def disclosureChevron (expanded : Bool) (direction : String) : Prop :=
  direction = if expanded then "up" else "down"

#guard (rules_for% [disclosureChevron]).permits false "down"
#guard (rules_for% [disclosureChevron]).permits true "up"

/--
Apply the same short transition to opening and closing, including nested
definitions, source windows, scenario rows and the contents menu. A second
selection can reverse the transition. Follow the reader's reduced motion
preference. Printing and the initial page layout need no animation.
-/
@[rule "When a reader expands or collapses content, animate the change unless the reader prefers reduced motion."]
def disclosureMotion (request : Bool × List DisclosureChange) (animated : List DisclosureChange)
    : Prop :=
  animated = if request.1 then [] else request.2

#guard (rules_for% [disclosureMotion]).permits (false, [.expand, .collapse]) [.expand, .collapse]
#guard ! (rules_for% [disclosureMotion]).permits (false, [.expand, .collapse]) [.expand]
#guard (rules_for% [disclosureMotion]).permits (true, [.expand, .collapse]) []

/--
Place each selected note beside its entity or relationship. Connect it with
a dashed line. Keep relationship arrows clear of notes and attach them
directly to their endpoints. Use a folded corner to distinguish a note
from an entity. Keep separate notes for different relationships between the
same entities. Inspecting Lean must not move the diagram.
-/
@[rule "Each domain note must connect to the declaration it explains, even when two declarations share a name."]
def domainNotes (subjects : List Lean.Name) (connections : List (Lean.Name × Lean.Name)) : Prop :=
  connections = subjects.map fun subject => (subject, subject)

#guard (rules_for% [domainNotes]).permits [`Orders.source, `Payments.source]
  [(`Orders.source, `Orders.source), (`Payments.source, `Payments.source)]
#guard ! (rules_for% [domainNotes]).permits [`Orders.source] [(`Orders.source, `Payments.source)]

/--
Reserve diagram notes for a surprising constraint or the reason for a
design decision. Select declarations by qualified name in `diagramNotes`.
By default, readers can see a definition by pointing to or focusing its name.
Keep the source control available in either case.
-/
@[rule "Show only the notes the author selects. Keep other definitions available on demand."]
def visibleNote (input : Bool × String) (shown : Option String × Option String) : Prop :=
  let (selected, description) := input
  shown
    = if description.isEmpty then
        (none, none)
      else if selected then
        (some description, none)
      else
        (none, some description)

#guard (rules_for% [visibleNote]).permits (true, "A refusal has no transaction.")
  (some "A refusal has no transaction.", none)
#guard (rules_for% [visibleNote]).permits (false, "A chapter groups declarations.")
  (none, some "A chapter groups declarations.")
#guard ! (rules_for% [visibleNote]).permits (false, "A chapter groups declarations.")
  (some "A chapter groups declarations.", none)
#guard ! (rules_for% [visibleNote]).permits (false, "A chapter groups declarations.") (none, none)
#guard (rules_for% [visibleNote]).permits (false, "") (none, none)

structure ConceptLink where
  source : String
  relationship : String
  target : String
deriving DecidableEq, Lean.FromJson

/--
The concept map is the minimized domain model. Read each arrow from
source to target. Use the relationship name as its
label. Resolve both ends by qualified declaration name. Preserve separate
relationships between the same entities. Use a stable order and the same
drawing in both editions. Keep the drawing visible on narrow screens.
Supply a description for screen readers. Omit the overview if the graph
cannot be drawn. Never infer a relationship from spelling or a scenario.
-/
@[rule "Both views of the domain model must show each declared relationship once, in its declared direction."]
def conceptMap (declared shown : List ConceptLink) : Prop :=
  shown.length = declared.length ∧ ∀ link ∈ declared, link ∈ shown

#guard Id.run do
  let links : List ConceptLink :=
    [⟨"Receipt", "source", "Account"⟩, ⟨"Receipt", "destination", "Account"⟩]
  let permits := (rules_for% [conceptMap]).permits links
  return permits links.reverse && ! permits (links.take 1)
    && ! permits [⟨"Receipt", "source", "Account"⟩, ⟨"Account", "destination", "Receipt"⟩]

private def countLabel (limit : Cardinality) : String :=
  match limit.maximum with
  | none => s!"{limit.minimum} or more"
  | some high => if high == limit.minimum then s!"Exactly {high}" else s!"{limit.minimum} to {high}"

/--
In the expanded diagram, place the relationship name in the middle of
the line. Read each end from the opposite entity. If each order contains
one to twenty seats and each seat belongs to one order, put “1 to 20” beside
Seat and “Exactly 1” beside Order.
-/
@[rule "Each end of an association must show how many instances of that entity can relate to one instance at the other end."]
def associationEnds (relationship : RelationshipDefinition) (labels : String × String) : Prop :=
  labels = (countLabel relationship.perTarget, countLabel relationship.perSource)

#guard Id.run do
  let seat : RelationshipDefinition := ⟨"belongsTo", "Seat", "Order", ⟨1, some 1⟩, ⟨1, some 20⟩⟩
  let permits := (rules_for% [associationEnds]).permits seat
  return permits ("1 to 20", "Exactly 1") && ! permits ("Exactly 1", "1 to 20")

/--
Use one diagram for the whole domain. Keep entities without relationships.
Draw each arrow between the cards it relates. When both ends belong to
the same entity, loop back to its card. Keep the groups together in a
single overview, including in print.
Keep the same rows and columns when expanding the diagram. Preserve
side-by-side entities, parallel arrows, and arrows that skip a row.
“Show properties” reveals each entity’s identity and the types of its properties,
along with relationship bounds, definitions, references, and source controls.
“Hide properties” leaves names and labelled arrows. A link to a declaration
or field expands the diagram at that item. Print the compact drawing with
the complete definitions.
-/
@[rule "Both views must show each entity once. The expanded view must show all properties in declaration order. The compact view must hide them."]
def domainViews
    (declared : List (String × List String))
    (views : List (String × List String) × List (String × List String))
    : Prop :=
  views.1.length = declared.length ∧ views.2.length = declared.length
    ∧ ∀ entity ∈ declared, (entity.1, []) ∈ views.1 ∧ entity ∈ views.2

#guard Id.run do
  let entities := [("Booking", ["number", "duration"]), ("Calendar", ["day"])]
  let names := [("Booking", []), ("Calendar", [])]
  let permits := (rules_for% [domainViews]).permits entities
  return permits (names, entities.reverse) && ! permits (entities, entities)
    && ! permits (names, entities ++ entities) && ! permits (names.take 1, entities)
    && ! permits (names, [("Booking", ["duration", "number"]), ("Calendar", ["day"])])

/--
Refit each boundary to the visible cards and their notes when the layout
changes. Omit a group when a chapter hides any of its members.
-/
@[rule "Showing properties must preserve each snapshot’s name and enclose the same entities as the compact diagram."]
def diagramGroups (compact expanded : List (String × List String)) : Prop := expanded = compact

#guard Id.run do
  let groups := [("Bookings", ["Booking", "Calendar"])]
  let permits := (rules_for% [diagramGroups]).permits groups
  return permits groups && ! permits [] && ! permits [("Bookings", ["Booking"])]

/--
Two snapshots can share an entity. Even when their boundaries would
overlap, list both on the entity in the expanded diagram and in print.
-/
@[rule "Each entity must list every snapshot that includes it, once each."]
def memberships (declared shown : List String) : Prop :=
  shown.Nodup ∧ (∀ name ∈ shown, name ∈ declared) ∧ ∀ name ∈ declared, name ∈ shown

#guard Id.run do
  let permits := (rules_for% [memberships]).permits ["Rulebook", "Audit"]
  return permits ["Audit", "Rulebook"] && ! permits ["Rulebook"] && ! permits ["Audit", "Audit"]

structure EntityHeading where
  typeface : String
  ink : String
  background : String
  outline : String
  cornerRadius : Nat
deriving DecidableEq

/--
Use the domain model’s bold serif names, tinted headers and square corners
for objects, states, participants, systems and activity outcomes. Give all four sides
the same fine outline. Use the same dotted background on screen. Keep the shapes
that distinguish use cases, decisions, and start and end markers.
-/
@[rule "In each theme, diagram cards must use the same heading style as the domain model in both views."]
def entityHeading (domain other : EntityHeading) : Prop := other = domain

#guard Id.run do
  let heading : EntityHeading := ⟨"Georgia", "pine", "mint", "sage", 0⟩
  let permits := (rules_for% [entityHeading]).permits heading
  return permits heading && ! permits { heading with cornerRadius := 5 }
    && ! permits { heading with typeface := "sans-serif" }

structure AssociationLabel where
  typeface : String
  italic : Bool
  weight : Nat
  ink : String
  outline : String
  strokeWidth : Nat
  boxed : Bool

/--
At the diagram’s natural size, draw the outline behind the lettering. Half
of a six-unit stroke remains visible on each side of the letter.
-/
@[rule "Use regular-weight italic serif labels for relationships, transitions, and branches. A contrasting outline must follow the letters and leave the background visible."]
def associationLabel (heading : EntityHeading) (label : AssociationLabel) : Prop :=
  label.typeface = heading.typeface ∧ label.italic = true ∧ label.weight = 400
    ∧ label.ink ≠ label.outline ∧ label.strokeWidth ≥ 6 ∧ label.boxed = false

#guard Id.run do
  let permits := (rules_for% [associationLabel]).permits ⟨"Georgia", "pine", "mint", "sage", 0⟩
  let label : AssociationLabel := ⟨"Georgia", true, 400, "teal", "white", 6, false⟩
  return permits label && ! permits { label with italic := false }
    && ! permits { label with weight := 700 } && ! permits { label with strokeWidth := 3 }
    && ! permits { label with boxed := true } && ! permits { label with outline := label.ink }

/--
Resize diagrams with the reading pane. Preserve the proportions of each
drawing and let tall diagrams continue down the page. A narrow pane may
use a portrait layout or a text alternative.
-/
@[rule "In the HTML book, each diagram must span the width of the reading pane."]
def diagramWidth (pane width : Nat) : Prop := width = pane

#guard (rules_for% [diagramWidth]).permits 860 860
#guard ! (rules_for% [diagramWidth]).permits 860 672
#guard ! (rules_for% [diagramWidth]).permits 390 672

/-- Keep the same proportions and layout as in the book. Readers can then zoom in. -/
@[rule "On opening the full-screen viewer, the entire diagram must fit on screen, including any visible properties."]
def mapFit (available : Nat × Nat) (drawing : Nat × Nat) : Prop :=
  0 < drawing.1 ∧ drawing.1 ≤ available.1 ∧ 0 < drawing.2 ∧ drawing.2 ≤ available.2

#guard (rules_for% [mapFit]).permits (320, 540) (320, 260)
#guard (rules_for% [mapFit]).permits (1280, 720) (240, 720)
#guard ! (rules_for% [mapFit]).permits (320, 540) (880, 540)
#guard ! (rules_for% [mapFit]).permits (1280, 720) (880, 2300)
#guard ! (rules_for% [mapFit]).permits (320, 540) (0, 0)

/--
Measure line width in hundredths of a screen pixel. Zoom changes the size of the drawing
and its labels. Keep the same line weight for each association, outline,
field divider and note leader in both views.
-/
@[rule "When the reader zooms a diagram, each line must keep its width on screen."]
def mapLineWidth (before : Nat) (after : Nat) : Prop := before > 0 ∧ after = before

#guard (rules_for% [mapLineWidth]).permits 150 150
#guard ! (rules_for% [mapLineWidth]).permits 150 600
#guard ! (rules_for% [mapLineWidth]).permits 150 75
#guard ! (rules_for% [mapLineWidth]).permits 0 0

/--
Use the same viewer for the domain model and the use cases. Tap the drawing
or use the expand button. Pinch or use the mouse wheel to zoom around the
point of interest. Drag to pan. Close with the × button or Escape.
Following a link out of the viewer opens the destination in the book.
-/
@[rule "Opening a diagram full screen must preserve the drawing. Closing it must return the reader to the same place."]
def mapViewer (opening : String × Nat) (views : List String × Nat) : Prop :=
  views.1 ≠ [] ∧ (∀ drawing ∈ views.1, drawing = opening.1) ∧ views.2 = opening.2

#guard (rules_for% [mapViewer]).permits ("map", 320) (["map", "map"], 320)
#guard ! (rules_for% [mapViewer]).permits ("map", 320) (["map"], 0)
#guard ! (rules_for% [mapViewer]).permits ("map", 320) (["map", "other"], 320)

inductive DomainSource where
  | popover (declaration : Lean.Name)
  | appendix (declaration : Lean.Name)
deriving DecidableEq

/--
In the HTML diagram, put a source icon at the right of each entity heading
and beside each relationship name. Keep the name plain. Open the declaration
in a popover without expanding the diagram. Provide a close button and support
Escape. In print, show only the linked appendix page beside each domain
or scenario heading. Provide a return link from the declaration.
Omit the control when there is no declaration to show.
-/
@[rule "Each domain source icon must open its own declaration in HTML. In print, link to that declaration in the appendix."]
def domainSource (input : Bool × Option Lean.Name) (target : Option DomainSource) : Prop :=
  target = input.2.map (if input.1 then DomainSource.appendix else DomainSource.popover)

#guard (rules_for% [domainSource]).permits (false, some `Payments.Account)
  (some (.popover `Payments.Account))
#guard ! (rules_for% [domainSource]).permits (false, some `Payments.Account)
  (some (.popover `Orders.Account))
#guard (rules_for% [domainSource]).permits (true, some `Orders.source)
  (some (.appendix `Orders.source))
#guard (rules_for% [domainSource]).permits (false, none) none

@[rule "In print, a domain or scenario heading must link to its Lean declaration with a plain page reference."]
def appendixReference (page : Nat) (reference : String) : Prop := reference = s!"Page {page}"

#guard (rules_for% [appendixReference]).permits 129 "Page 129"
#guard ! (rules_for% [appendixReference]).permits 129 "Source · Page 129"

/--
Publish the Typst PDF beside the HTML file with the same base name.
Make Print / PDF a direct relative link that works offline without JavaScript.
Do not invoke the browser's print dialog. Omit the link for HTML-only editions.
-/
@[rule "When a Typst PDF accompanies the HTML rulebook, Print / PDF must open that file."]
def pdfLink (companion : Option String) (links : List String) : Prop := links = companion.toList

#guard (rules_for% [pdfLink]).permits (some "index.pdf") ["index.pdf"]
#guard ! (rules_for% [pdfLink]).permits (some "index.pdf") ["index.typ"]
#guard (rules_for% [pdfLink]).permits none []

/--
The diagram already gives the fields and their types. Explain the entity's purpose
and link to the requirements that use it. A reference can name the type or one of its
projections, directly or through a published definition. Do not match words in titles.
Keep the complete reference available by chapter and preserve direct links to every item.
-/
@[rule "Each entity must link each requirement that references the entity or its fields once, in reading order."]
def entityReferences (uses : List (String × Bool)) (links : List String) : Prop :=
  links = ((uses.filter Prod.snd).map Prod.fst).eraseDups

#guard (rules_for% [entityReferences]).permits
  [("ownership", true), ("other", false), ("ownership", true), ("titles", true)]
  ["ownership", "titles"]

/--
In HTML, put the reference count on the entity in the diagram. Open the links
in a popover. Readers can use a pointer, touch or the keyboard. Keep the
reference count separate from the source icon.
-/
@[rule "When an entity has references, its diagram must show their count. When it has none, omit the control."]
def referenceCount (links : List String) (shown : Option Nat) : Prop :=
  shown = if links.isEmpty then none else some links.length

#guard (rules_for% [referenceCount]).permits ["ownership", "titles"] (some 2)
#guard (rules_for% [referenceCount]).permits [] none
#guard ! (rules_for% [referenceCount]).permits [] (some 0)

/--
Allow enough room for the widest number in the reference list. Align
wrapped titles, field names and evidence with the start of the title.
-/
@[rule "All references in a list must share one number column and one title column."]
def referenceColumns (rows : List (Nat × Nat)) (columns : Nat × Nat) : Prop :=
  columns.1 < columns.2 ∧ ∀ row ∈ rows, row = columns

#guard (rules_for% [referenceColumns]).permits [(0, 42), (0, 42)] (0, 42)
#guard ! (rules_for% [referenceColumns]).permits [(0, 36), (0, 42)] (0, 42)

@[rule "In lists of fields, requests, or references, join two items with “and”. For three or more items, use commas, including a comma before “and”."]
def fieldList (names : List String) (shown : String) : Prop :=
  shown
    = match names with
      | [] => ""
      | [name] => name
      | [a, b] => a ++ " and " ++ b
      | _ => String.intercalate ", " names.dropLast ++ ", and " ++ names.getLast?.getD ""

#guard (rules_for% [fieldList]).permits ["name", "title"] "name and title"
#guard (rules_for% [fieldList]).permits ["number", "scenario", "status"]
  "number, scenario, and status"
#guard (rules_for% [fieldList]).permits ["R35", "R52"] "R35 and R52"
#guard (rules_for% [fieldList]).permits ["R35", "R52", "R54"] "R35, R52, and R54"
#guard [[], ["one"], ["one", "two"], ["one", "two", "three", "four"]].all fun fields =>
  (rules_for% [fieldList]).permits fields (Reglur.Reading.enumerate fields)

/--
Keep the original scenario numbers. Follow the chapter order in the book,
then list shared scenarios under “Across the book”. If no scenario belongs
to a chapter, omit the extra heading.
-/
@[rule "In print, show each chapter’s scenarios under one heading, in declaration order. Omit empty chapters."]
def scenarioSections
    (input : List String × List (Option String)) (sections : List (Option String × List Nat))
    : Prop :=
  let (chapters, owners) := input
  sections
    = (chapters.map some ++ [none]).filterMap fun ownerId =>
      let numbers :=
        (owners.zipIdx 1).filterMap fun ((owner, i) : Option String × Nat) =>
          if owner == ownerId then some i else none
      if numbers.isEmpty then none else some (ownerId, numbers)

#guard Id.run do
  let permits :=
    (rules_for% [scenarioSections]).permits
      (["Orders", "Returns", "Payments"], [some "Orders", none, some "Payments", some "Orders"])
  return permits [(some "Orders", [1, 4]), (some "Payments", [3]), (none, [2])]
    && ! permits [(some "Orders", [1]), (none, [2]), (some "Payments", [3]), (some "Orders", [4])]

/-- Let a long line wrap. Omit empty groups of references. -/
@[rule "In print, group the references for each entry in one paragraph."]
def referenceLine (parts : List (Option String)) (paragraphs : List (List String)) : Prop :=
  let items := parts.filterMap id
  paragraphs = if items.isEmpty then [] else [items]

#guard Id.run do
  let permits :=
    (rules_for% [referenceLine]).permits [some "Illustrated by S03", none, some "Proved by P04"]
  return permits [["Illustrated by S03", "Proved by P04"]]
    && ! permits [["Illustrated by S03"], ["Proved by P04"]]

#guard (rules_for% [referenceLine]).permits [none, none] []

structure Rectangle where
  left : Nat
  right : Nat
  top : Nat
  bottom : Nat

/--
In the domain diagram, allow for zoom and panning. Prefer a position
beside the entity. On a narrow screen, try above and below it. If the entity
fills the screen, keep at least the active field visible.
-/
@[rule "When space permits, the tooltip must leave the entire entity visible."]
def tooltipPosition (entity tip : Rectangle) : Prop :=
  tip.right ≤ entity.left ∨ entity.right ≤ tip.left ∨ tip.bottom ≤ entity.top
    ∨ entity.bottom ≤ tip.top

#guard (rules_for% [tooltipPosition]).permits ⟨10, 90, 20, 80⟩ ⟨98, 160, 40, 60⟩
#guard ! (rules_for% [tooltipPosition]).permits ⟨10, 90, 20, 80⟩ ⟨10, 90, 0, 50⟩

/--
Show the conditions and consequences of named requirements checked in written
examples of an action. Show each requirement independently. Their order does not
give them priority. Use the same monospace size, background and fine border
for literal values in the condition and the response.
Link each branch to its requirement and the available evidence.
Keep a requirement without a complete reading in the reference.
-/
@[rule "An action map must show only checked requirements with a complete reading. A scenario alone cannot establish that the map is exhaustive."]
def actionMap (checked : List (String × Bool)) (branches : List String) : Prop :=
  branches = ((checked.filter Prod.snd).map Prod.fst).eraseDups

#guard (rules_for% [actionMap]).permits [("accept", true), ("other", false)] ["accept"]

/--
“Proved exhaustive by” names the proof that for every input the displayed
rules permit exactly one response. Several rows may require the same response.
Centre this caption below the last row, with a link to the proof. Set
the link and explanation in italics, slightly smaller than the guide.
Omit it when there is no such proof. Make clear that the guarantee concerns
the displayed rules. A proof that one chosen response satisfies the rules
does not exclude other responses.
-/
@[rule "Close the action map with a centred link to each proof that its displayed rules determine exactly one response for every input."]
def exhaustiveMap
    (input : List Lean.Name × List (Lean.Name × List Lean.Name)) (links : List Lean.Name)
    : Prop :=
  let shown := input.1.eraseDups
  links
    = (input.2.filter fun (_, rules) =>
      !shown.isEmpty && shown.all rules.contains && rules.all shown.contains).map Prod.fst

#guard Id.run do
  let proofs := [(`complete, [`A.yes, `A.no]), (`other, [`B.yes, `A.no])]
  let permits := (rules_for% [exhaustiveMap]).permits
  return permits ([`A.no, `A.yes], proofs) [`complete] && permits ([`A.yes], proofs) []
    && ! permits ([`A.yes], proofs) [`complete] && permits ([`A.yes, `A.no, `A.extra], proofs) []
    && permits ([`A.yes, `A.no], []) []

structure Activity where
  decisions : List (String × String)
  complete : Bool

/--
In HTML, place an activity diagram beside the action or decision table it explains.
Use symbolic inputs. Derive the guards and expected responses from the checked expression.
Follow the first matching branch. Keep each diagram within the scope of its enclosing conditions.
Prefer short questions about the domain. For a negated test, ask the positive question and exchange the Yes and No branches.
Show the response kind and any fixed refusal reason. Keep the checked expression available for details.
If the whole decision cannot be recognised, omit the diagram. Never infer a guard or a general outcome from examples or explored paths.
-/
@[rule "An activity diagram must preserve every recognised decision and its priority. It must not present a partial decision as complete."]
def activityDiagram (source : Activity) (shown : Option (List (String × String))) : Prop :=
  shown = if source.complete then some source.decisions else none

#guard ! (rules_for% [activityDiagram]).permits
  ⟨[("invalid", "refused"), ("otherwise", "booked")], true⟩
  (some [("otherwise", "booked"), ("invalid", "refused")])
#guard (rules_for% [activityDiagram]).permits ⟨[("invalid", "refused")], false⟩ none

/--
Two branches can give the same response. Explain the selected branch, including
the answers that allowed the decision to continue past earlier alternatives.
-/
@[rule "Explain an expected response with the ordered questions and answers on its path."]
def responsePath (path shown : List (String × Bool)) : Prop := shown = path

#guard ! (rules_for% [responsePath]).permits [("Account exists", true), ("Account closed", true)]
  [("Account closed", true)]

structure ExplanationIcon where
  accessibleName : String
  separateLine : Bool
deriving DecidableEq

/--
In HTML, use the disclosure chevron beside the response in an activity
diagram or action map. Keep the whole row selectable by pointer or keyboard.
Give the icon an accessible name. Omit it when there is no explanation.
-/
@[rule "An explanation icon must share the response's space without adding a separate line."]
def explanationIcon (hasExplanation : Bool) (shown : Option ExplanationIcon) : Prop :=
  shown = if hasExplanation then some ⟨"Why this response?", false⟩ else none

#guard (rules_for% [explanationIcon]).permits true (some ⟨"Why this response?", false⟩)
#guard (rules_for% [explanationIcon]).permits false none

structure WrittenStep where
  exampleNumber : Nat
  position : Nat
  declarations : List String
deriving DecidableEq

/--
List the named rules and laws that the model checked at these steps
under “Requirements checked”. Under “Scenarios”, list the written scenarios
that use the action or event, including steps without a prediction.
Use the same compact layout for both lists. Show the links directly.
-/
@[rule "On each action and event, group links to checked requirements and links to scenarios under separate labels."]
def stepReferences (available : Bool × Bool) (labels : List String) : Prop :=
  labels
    = (if available.1 then ["Requirements checked"] else [])
      ++ (if available.2 then ["Scenarios"] else [])

#guard (rules_for% [stepReferences]).permits (true, true) ["Requirements checked", "Scenarios"]
#guard (rules_for% [stepReferences]).permits (false, true) ["Scenarios"]
#guard (rules_for% [stepReferences]).permits (false, false) []
#guard ! (rules_for% [stepReferences]).permits (true, true) ["Scenarios"]

/--
Open an action from its use case or an event from the events list.
Show the description, inputs, known requester role for an action and the checked handler.
Link both ways between the declaration and each written occurrence, including concurrent groups.
In HTML, put subdued step links directly after the scenario title and let them wrap as needed.
List a group once per declaration. Keep occurrences after a group even when no prediction is available.
Never use a display title, shared handler name or matching response to identify the declaration.
Fixtures remain setup. Scenarios illustrate behaviour; they do not establish all possible outcomes.
-/
@[rule "Each action and event must link to its written steps in order. Each step must link back to its declarations."]
def occurrences (input : String × List WrittenStep) (links : List (Nat × Nat)) : Prop :=
  links
    = input.2.filterMap fun step =>
      if step.declarations.contains input.1 then some (step.exampleNumber, step.position) else none

#guard (rules_for% [occurrences]).permits
  (
    "Clock.tick",
    [⟨1, 1, ["Other.tick"]⟩, ⟨1, 2, ["Clock.tick", "Clock.tick"]⟩, ⟨1, 3, ["Clock.tick"]⟩]
  )
  [(1, 2), (1, 3)]

@[rule "Number actions, events and scenarios separately. Use A for actions, E for events and S for scenarios."]
def itemNumbers (counts : Nat × Nat × Nat) (codes : List String × List String × List String)
    : Prop :=
  let series := fun (tag : String) (count : Nat) =>
    (List.range' 1 count).map fun n => tag ++ (if n < 10 then "0" else "") ++ toString n
  codes = (series "A" counts.1, series "E" counts.2.1, series "S" counts.2.2)

#guard (rules_for% [itemNumbers]).permits (1, 1, 2) (["A01"], ["E01"], ["S01", "S02"])

/--
In both editions, link each number to its declaration. In HTML, selecting
the number must not toggle the row. Keep concurrent steps together, with one
link per distinct declaration in written order. Setup has no number.
-/
@[rule "In a scenario table, show the linked action or event number before the step title."]
def stepNumbers (codes : List String) (linksBeforeTitle : List (String × String)) : Prop :=
  linksBeforeTitle = codes.eraseDups.map fun code => (code, code)

#guard (rules_for% [stepNumbers]).permits ["A02", "E01", "A02"] [("A02", "A02"), ("E01", "E01")]
#guard ! (rules_for% [stepNumbers]).permits ["A02"] [("A02", "A01")]
#guard (rules_for% [stepNumbers]).permits [] []

/--
Show the response kind for a direct outcome. For a decision, retain branch priority.
If the response cannot be derived, name the handler and direct the reader to its checked expression.
Do not diagnose a missing business rule from a limitation of the reader.
For a direct list map that constructs one announcement per item, identify the constructor
and the source collection. The collection can be empty. Do not promise delivery.
Include the author's explanation of the source definition when available.
-/
@[rule "A response summary must use the checked handler. An unrecognised response must leave the question open."]
def responseSummary (derived : Option (List String)) (summary : List String × Bool) : Prop :=
  summary = ((derived.getD []).eraseDups, derived.isNone)

#guard ! (rules_for% [responseSummary]).permits none (["accepted"], false)

/--
A response selected inside an outcome can depend on a condition or on a choice
between constructors. Read the alternatives from the handler, not the written scenarios.
If any branch is unknown, do not claim a complete list. Put a colon between
a response and its details, as in “Refused: Taken”.
-/
@[rule "For a conditional response, Reglur must read both alternatives before listing the possible responses."]
def responseAlternatives (branches : List (Option String)) (summary : Option (List String))
    : Prop :=
  summary = (branches.mapM id).map List.eraseDups

#guard (rules_for% [responseAlternatives]).permits [some "Passed", none] none
#guard (rules_for% [responseAlternatives]).permits [some "Passed", some "Failed"]
  (some ["Passed", "Failed"])

/--
For each predicted action or event, use the model's response, announcements, and observations
before and after the step. Link to the declarations behind the selected checks that apply.
Distinguish a broken check from a check that cannot read the step. Neither is evidence about the SUT.
Keep this evidence linked to the exact step. A check may depend on the input or the preceding state.
At the declaration, list the distinct named requirements checked in its examples.
Do not present this list as exhaustive or attribute a group check to an individual request.

For simultaneous requests, show checks on the model replay in written order.
Label this order explicitly. It is one example of a possible execution. Keep
its responses separate from the expected response.
-/
@[rule "For each business step, list the applicable model checks in selection order. Omit checks for setup."]
def exampleChecks
    (input : Bool × List (Except String (Option Bool))) (results : List (Nat × String))
    : Prop :=
  results
    = if input.1 then
        input.2.zipIdx.filterMap fun (result, i) =>
          match result with
          | .ok none => none
          | .ok (some true) => some (i, "kept")
          | .ok (some false) => some (i, "broken")
          | .error _ => some (i, "unreadable")
      else
        []

#guard (rules_for% [exampleChecks]).permits
  (true, [.ok none, .ok (some false), .ok (some true), .error "view"])
  [(1, "broken"), (2, "kept"), (3, "unreadable")]

/--
In the Checks appendix, list each distinct sequence of passing checks once.
Link it to all the scenario steps where that sequence passed.
-/
@[rule "In printed scenarios, show only broken or unreadable checks beside the step. List passing checks in the appendix."]
def printedChecks (results : List (Nat × String)) (shown : List (Nat × String) × List Nat) : Prop :=
  shown.1 = results.filter (·.2 != "kept") ∧ shown.2 = (results.filter (·.2 == "kept")).map Prod.fst

#guard (rules_for% [printedChecks]).permits [(1, "kept"), (2, "kept")] ([], [1, 2])
#guard (rules_for% [printedChecks]).permits [(1, "broken"), (2, "kept"), (3, "unreadable")]
  ([(1, "broken"), (3, "unreadable")], [2])

/--
In an expanded step, list the requirement numbers and titles in aligned rows. A tick means
the check passed. Name each problem in words and show the affected rows immediately.
Do not repeat the declaration's internal name or imply a result from the SUT.

In the audit, show results from the system under test first. Summarise the model's
predictions separately. Indicate whether each response met the requirement.
Link each result to its scenario step. A failed scenario is the correct response
when the rule requires Reglur to detect an error.
-/
@[rule "An expanded step must show how many model checks held. If any check broke or was unreadable, open the list."]
def stepSummary (results : List String) (summary : Option (Nat × Bool)) : Prop :=
  summary
    = if results.isEmpty then
        none
      else
        some ((results.filter (· == "kept")).length, results.any (· != "kept"))

#guard (rules_for% [stepSummary]).permits [] none
#guard (rules_for% [stepSummary]).permits ["kept", "kept"] (some (2, false))
#guard (rules_for% [stepSummary]).permits ["kept", "unreadable", "broken"] (some (1, true))

/--
In both editions, a reaction diagram for a direct list map must show the source
collection, the empty case and the announcement for each item. Use text when labels do not fit.
Do not infer a delivery, recipient or order relative to the response.
-/
@[rule "An empty collection must produce no announcements. Otherwise, each item must produce one announcement in list order."]
def mappedReaction (input : List String × (String → String)) (notices : List String) : Prop :=
  notices = input.1.map input.2

@[rule "When a diagram asks the opposite question, it must exchange the two branches."]
def questionDirection (source : Bool × String × String) (answers : String × String) : Prop :=
  answers = if source.1 then source.2.swap else source.2

#guard (rules_for% [questionDirection]).permits (true, "refuse", "continue") ("continue", "refuse")

/--
In both editions, draw the declared run lifecycle as a state machine.
Waiting can lead directly to Not run. Only Running can lead to Passed, Failed
or Cut short. Mark each ending where it occurs. Do not insert a transition
to make all paths the same length. When a drawing is available, omit the
separate list of states and transitions. Keep the checked source available.
-/
@[rule "The run status diagram must show the initial state, every declared transition and all four terminal states."]
def runDiagram
    (declared : Reglur.Lifecycle Execution.Status)
    (drawing : Option (Reglur.Lifecycle Execution.Status))
    : Prop :=
  drawing.map (fun d => (d.initial, d.transitions, d.terminal))
    = some (declared.initial, declared.transitions, declared.terminal)

#guard (rules_for% [runDiagram]).permits Execution.progress (some Execution.progress)
#guard ! (rules_for% [runDiagram]).permits Execution.progress none
#guard ! (rules_for% [runDiagram]).permits Execution.progress
  (some { Execution.progress with terminal := [.passed, .failed, .cutShort] })

/--
On narrow screens the lifecycle can run from top to bottom. Keep the
states and transition labels upright, with every state visible and its
arrows attached, whichever way the diagram reads.
-/
@[rule "Each end of a lifecycle arrow must meet the boundary of its state."]
def lifecycleEndpoint (state : Rectangle) (point : Nat × Nat) : Prop :=
  let (x, y) := point
  (x = state.left ∨ x = state.right) ∧ state.top ≤ y ∧ y ≤ state.bottom
    ∨ (y = state.top ∨ y = state.bottom) ∧ state.left ≤ x ∧ x ≤ state.right

#guard Id.run do
  let attached := (rules_for% [lifecycleEndpoint]).permits ⟨10, 130, 20, 100⟩
  return attached (10, 60) && attached (70, 20) && attached (80, 100) && ! attached (70, 60)
    && ! attached (70, 110) && ! attached (150, 20)

structure LifecycleEdge where
  lifecycle : Lean.Name
  before : Lean.Name
  after : Lean.Name
deriving DecidableEq

/--
Link an arrow to each published proof that concludes `Lifecycle.Allows`
for its lifecycle and ordered pair of states. Follow positive conclusions
as for requirements. A hypothesis, the reverse direction or a different
lifecycle using the same states cannot establish this transition.
Show the related requirements with the proof. A short proof name can
label an otherwise unlabelled arrow when only one proof applies.
-/
@[rule "Each lifecycle arrow must link to the proofs that establish that exact transition."]
def transitionProofs
    (input : LifecycleEdge × List (Lean.Name × LifecycleEdge)) (shown : List Lean.Name)
    : Prop :=
  shown = ((input.2.filter (·.2 == input.1)).map Prod.fst).eraseDups

#guard Id.run do
  let claims : List (Lean.Name × LifecycleEdge) := [
    (`start, ⟨`progress, `waiting, `running⟩),
    (`other, ⟨`different, `waiting, `running⟩), (`reverse, ⟨`progress, `running, `waiting⟩)
  ]
  let permits := (rules_for% [transitionProofs]).permits (⟨`progress, `waiting, `running⟩, claims)
  return permits [`start] && ! permits [`start, `other] && ! permits [`reverse]

structure TransitionEvidence where
  declaredEdge : Bool
  sameUpdate : Bool
  outcomes : List (String × Bool)

/--
In HTML, let readers select a lifecycle arrow to inspect the request, conditions and expected responses.
Match the decision and the update by their checked response declaration, collection, identity input, state field and requested field.
Use the update rule's acceptance test to distinguish a change from a refusal.
Keep the alternatives in decision order. Link both rules and any observed scenario step.
A scenario illustrates a change. It cannot supply a missing condition or establish a general rule.
Keep the declared lifecycle visible even when the rules cannot explain an arrow.
-/
@[rule "A lifecycle must show only declared transitions. Each explanation must distinguish the outcomes that change the state from those that preserve it."]
def transitionExplanation (source : TransitionEvidence) (shown : List (String × Bool)) : Prop :=
  shown
    = if source.declaredEdge && source.sameUpdate && source.outcomes.any Prod.snd then
        source.outcomes
      else
        []

#guard (rules_for% [transitionExplanation]).permits
  ⟨true, true, [("closed", true), ("remaining", false)]⟩ [("closed", true), ("remaining", false)]
#guard (rules_for% [transitionExplanation]).permits ⟨true, false, [("closed", true)]⟩ []
#guard (rules_for% [transitionExplanation]).permits ⟨false, true, [("closed", true)]⟩ []

structure Capability where
  action : String
  role : Option String
  purpose : Authoring.Purpose

/--
When the author supplies no use cases, show the requests for each business role.
Apply the requester declaration to each action constructor with symbolic inputs.
Use a role only when it reduces to a fixed name. Omit setup, all events
and cases where the role depends on a particular input. Group requests by role.
Use the system name as the boundary. Keep the connecting lines clear of the
role name. A request can still be refused. Link each request in the diagram
to the corresponding action.
-/
@[rule "Derive each requester's role from its declaration. Do not infer the role from examples."]
def useCases (actions : List Capability) (links : List (String × String)) : Prop :=
  links = actions.filterMap fun a => if a.purpose == .action then a.role.map (·, a.action) else none

#guard (rules_for% [useCases]).permits
  [
    ⟨"book", some "Customer", .action⟩, ⟨"wait", some "Customer", .event⟩,
    ⟨"prepare", some "Customer", .fixture⟩
  ]
  [("Customer", "book")]

/--
An actor is a role outside the system. A named participant can play that role
in a scenario. Neither participation nor specialisation grants permission.
In the interactive edition, select an actor to see its goals, including
inherited ones. Leave the list out of the ordinary reading flow.
-/
@[rule "Selecting an actor must show its own use cases and those of all its general roles, once each."]
def actorGoals (actor : Actor × List (String × List String)) (goals : List String) : Prop :=
  goals
    = (actor.2.filterMap fun (goal, roles) =>
      if roles.any (actor.1.name :: actor.1.generalRoles).contains then
        some goal
      else
        none).eraseDups

#guard (rules_for% [actorGoals]).permits
  (
    ⟨"Author", ["Reader"]⟩,
    [("Read", ["Reader", "Author"]), ("Write", ["Author"]), ("Pay", ["Buyer"])]
  )
  ["Read", "Write"]

inductive UseCaseMark where
  | actor (role : String)
  | goal (declaration : String)
  | specializes (role general : String)
  | pursues (role declaration : String)
  | includes (goal shared : String)
  | extendsAt (extension base : String)
deriving DecidableEq

/--
Place the actors outside one system boundary and all goals inside, including
shared behaviour with no direct actor. A hollow triangle points to the more
general role. Draw only direct participation: follow the triangle to find
inherited goals. Dashed arrows point to the included goal or the base of an
extension. Keep the extension points and conditions in the linked details.
When there are no declared goals, use the actions with known requesters.
Do not repeat the diagram as an index of actors and goals. In print,
follow the diagram with the full entries.
-/
@[rule "Both editions must show one use case diagram with each actor, goal and direct relationship exactly once."]
def useCaseOverview (intent : Intent) (diagrams : List (List UseCaseMark)) : Prop :=
  let declared : List UseCaseMark :=
    intent.actors.flatMap fun actor =>
      .actor actor.name :: actor.generalRoles.map (.specializes actor.name)
  let goals : List UseCaseMark :=
    intent.useCases.flatMap fun goal =>
      [.goal goal.name] ++ goal.actors.map (fun role => .pursues role goal.name)
        ++ goal.definition.includes.map (.includes goal.name)
        ++ goal.extensions.map (fun link => .extendsAt goal.name link.base)
  let requests : List UseCaseMark :=
    intent.actions.flatMap fun action =>
      match action.requester with
      | none => []
      | some role => [.actor role, .goal action.name, .pursues role action.name]
  let expected := (if goals.isEmpty then requests else declared ++ goals).eraseDups
  if expected.isEmpty then
    diagrams = []
  else
    diagrams.length = 1 ∧ diagrams.flatten.Nodup ∧ diagrams.flatten ⊆ expected
      ∧ expected ⊆ diagrams.flatten

#guard Id.run do
  let goal : UseCase := ⟨"read", ["Reader"], { contract.intent := "Read" }, []⟩
  let intent : Intent := ⟨[⟨"Author", ["Reader"]⟩, ⟨"Reader", []⟩], [goal], []⟩
  let permits := (rules_for% [useCaseOverview]).permits intent
  let roles : List UseCaseMark := [.actor "Author", .actor "Reader", .specializes "Author" "Reader"]
  let marks := roles ++ [.goal "read", .pursues "Reader" "read"]
  return permits [marks] && ! permits [roles, marks.drop 3] && ! permits [.goal "read" :: marks]
    && ! permits [.pursues "Author" "read" :: marks]

/--
Pause over a goal for 350 ms to preview its full entry, including the
actor’s intent, contract, relationships and scenarios. Moving within the
goal continues the wait. Leaving early cancels it. Fade the preview in
over 100 ms unless the reader prefers reduced motion. Keyboard focus,
selection and direct links open the entry immediately. Keep the entry open
while the pointer moves onto its links.
Keep the entries in the reading flow when scripting is unavailable.
-/
@[rule "Preview a goal after a brief hover or immediately on focus or selection. Keep its links usable and omit the separate list of entries."]
def goalPreview (input : Option String × Option Nat) (visible : List String) : Prop :=
  visible = if input.2.any (· < 350) then [] else input.1.toList

#guard Id.run do
  let permits := (rules_for% [goalPreview]).permits
  return permits (none, none) [] && permits (some "edit", some 349) []
    && permits (some "edit", some 350) ["edit"] && permits (some "edit", none) ["edit"]
    && ! permits (some "edit", some 100) ["edit"]
    && ! permits (some "edit", none) ["edit", "assemble"]
    && ! permits (some "edit", none) ["create"]

/--
Link the goals in the diagram to their full entries. In HTML, hovering
over a shortened label or focusing it with the keyboard reveals the full name.
This applies to the actor, the system and both ends of an inclusion or extension.
-/
@[rule "A long name must keep its place in the use case diagram. End a shortened label with an ellipsis."]
def useCaseLabel (name : String) (shown : String × Option String) : Prop :=
  let start := (shown.1.dropEnd 1).toString
  shown = (name, none)
    ∨ (start ≠ "" ∧ start ≠ name ∧ name.startsWith start ∧ shown = (start ++ "…", some name))

#guard Id.run do
  let title := "Turn a C# scenario into runnable cases"
  let permits := (rules_for% [useCaseLabel]).permits title
  return permits (title, none) && permits ("Turn a C# scenario…", some title)
    && ! permits ("Turn a C# scenario…", none) && ! permits ("Other…", some title)
    && ! permits ("", none)

def Goal.grounded (goals : List (String × Goal)) (known : List String) : Nat → Goal → Bool
  | 0, _ => false
  | depth + 1, goal =>
    (!goal.includes.isEmpty || !goal.contract.intent.trimAscii.isEmpty
        || !goal.contract.clauses.isEmpty)
      && goal.contract.clauses.all known.contains
      && goal.includes.all fun id => (goals.lookup id).any (Goal.grounded goals known depth)

/--
An actor can have a goal before the author writes any actions or scenarios.
An included goal can be shared and need not have a direct actor. Each chain
of inclusions ends in an intent or a requirement of this book.
-/
@[rule "A use case must state an intent, cite requirements of this book or include a goal that does."]
def groundedGoal (book : List (String × Goal) × List String) (goal : Goal) : Prop :=
  goal.grounded book.1 book.2 (book.1.length + 1) = true

#guard Id.run do
  let goals : List (String × Goal) :=
    [("Validate", { contract.intent := "Check my book" }), ("Loop", { includes := ["Loop"] })]
  let permits := (rules_for% [groundedGoal]).permits (goals, ["validate", "publish"])
  return permits { includes := ["Validate"] } && permits { contract.success := ["publish"] }
    && ! permits {} && ! permits { contract.preconditions := ["unknown"] }
    && ! permits { includes := ["Loop"] }
    && ! permits { includes := ["Missing"], contract.success := ["publish"] }

/--
Preconditions describe the starting situation for success. A refusal can
illustrate the goal too. Guarantees apply even on refusal. Naming a requirement
here neither selects a check nor supplies evidence that the SUT meets it.
-/
@[rule "Publish the actor’s intent, preconditions, successful outcome, guarantees and other requirements separately, in declaration order."]
def goalContract (declared : Contract) (published : Contract) : Prop := published = declared

structure Illustration where
  scenario : String
  goals : List String
  actions : List String
  events : List String

/--
Use the recorded steps of explicitly linked scenarios, including every member
of a simultaneous request. Omit setup. Sharing a step or a requirement does
not associate two goals. A title need not identify a unique scenario.
-/
@[rule "Show the scenarios illustrating each goal and the actions and events in those scenarios, once each in order of first appearance."]
def goalExamples (input : String × List Illustration) (shown : Examples) : Prop :=
  let stories := input.2.filter (·.goals.contains input.1)
  shown
    = ⟨
      stories.map (·.scenario),
      (stories.flatMap (·.actions)).eraseDups,
      (stories.flatMap (·.events)).eraseDups
    ⟩

#guard Id.run do
  let contract : Contract := {
    intent := "Join"
    preconditions := ["invited"]
    success := ["enrolled"]
  }
  let matchesGoal := (rules_for% [goalContract]).permits contract
  let matchesStories :=
    (rules_for% [goalExamples]).permits (
      "join",
      [
        ⟨"one", ["buy", "join"], ["invite", "claim", "claim"], ["paid"]⟩,
        ⟨"two", ["buy"], ["add"], []⟩, ⟨"three", ["join"], ["claim"], []⟩
      ]
    )
  return matchesGoal contract && ! matchesGoal { contract with success := [] }
    && matchesStories ⟨["one", "three"], ["invite", "claim"], ["paid"]⟩
    && ! matchesStories ⟨["one"], ["claim"], []⟩

/--
The base use case stands on its own. Show the extension, the point in the
base where it applies, and the condition for including it.
-/
@[rule "An extension must name an extension point of its base use case and state when it applies."]
def extensionPoint (base : Goal) (extension : String × String) : Prop :=
  extension.1 ∈ base.points ∧ extension.1.trimAscii.isEmpty = false
    ∧ extension.2.trimAscii.isEmpty = false

#guard Id.run do
  let permits := (rules_for% [extensionPoint]).permits { points := ["Result"] }
  return permits ("Result", "The replies differ") && ! permits ("Start", "The replies differ")
    && ! permits ("Result", " ")

/--
Measure each coordinate from the centre in units of the corresponding half-axis.
Allow one percent for drawing the curve in either edition.
-/
@[rule "Draw each use case as a Danish superellipse with exponent 2.5."]
def useCaseOutline (x y : Float) : Prop := ((x.abs ^ 2.5 + y.abs ^ 2.5) ^ 0.4 - 1).abs ≤ 0.01

#guard (rules_for% [useCaseOutline]).permits (-1) 0
#guard (rules_for% [useCaseOutline]).permits 0.758 0.758
#guard ! (rules_for% [useCaseOutline]).permits 0.707 0.707

structure ObjectView where
  observed : Bool
  uniqueKeys : Bool
  links : List (String × String)

/--
An object diagram illustrates one relationship in one observer's view after a step.
Use the declared keys for identity. Show the observed values of the resources.
Only draw links supported by the checked relationship and the same snapshot.
For compact diagrams, focus on resources with a lifecycle and a direct link to another entity by key.
Omit a diagram when the keys are ambiguous, the view is missing or the layout would hide a resource.
An example describes the model's expected state. It is not evidence of an actual response.
Use the same standalone drawings for the HTML and Typst editions.
-/
@[rule "Every object link must relate identified records from the same observation. Missing observations must not supply objects."]
def objectLinks (view : ObjectView) (shown : List (String × String)) : Prop :=
  shown = if view.observed && view.uniqueKeys then view.links else []

#guard (rules_for% [objectLinks]).permits ⟨true, true, [("101", "Jane"), ("303", "Jane")]⟩
  [("101", "Jane"), ("303", "Jane")]
#guard (rules_for% [objectLinks]).permits ⟨true, false, [("101", "Jane")]⟩ []
#guard (rules_for% [objectLinks]).permits ⟨false, true, [("101", "Jane")]⟩ []

-- Inspect the first two seats and their links to the order in Add twice.
#guard Id.run do
  let .ok data := Courses.rulebook.reportData
    | return false
  let .arr #[_, group] := data.getObjValD "useCases"
    | return false
  let .arr #[request] := group.getObjValD "requests"
    | return false
  let .str role := group.getObjValD "role"
    | return false
  let .str action := request.getObjValD "action"
    | return false
  let .ok (figure :: _) := data.getObjValAs? (List Lean.Json) "objects"
    | return false
  let .ok links := figure.getObjValAs? (List (String × String)) "links"
    | return false
  return (role, action) == (Courses.learner.role, Courses.Goals.enrol.title)
    && request.getObjValD "declaration" == .str (``Courses.Goals.enrol).toString
    && (rules_for% [objectLinks]).permits
      ⟨true, true, [("Seat 1", "Order 1"), ("Seat 2", "Order 1")]⟩ links
    && figure.getObjValD "relationship" == .str "belongsTo"
    && (figure.getObjValAs? String "svg").toOption.any fun svg =>
      svg.contains "Allocation: available" && svg.contains "Price: €50.00"

/--
In HTML, preserve integer digits in keys, field values, responses, inputs and displayed JSON.
Do not treat an integer as a quoted string. Compare exact values when identifying resources,
grouping process outcomes and detecting changes. A field formatter changes only the reading.
Use its text for that declared field in the resource column and object diagram.
-/
@[rule "The reader must distinguish unequal integers even when both round to the same floating-point value."]
def integerReading (values : Nat × Nat) (shown : String × String) : Prop :=
  shown = (toString values.1, toString values.2)

#guard (rules_for% [integerReading]).permits (9007199254740992, 9007199254740993)
  ("9007199254740992", "9007199254740993")

structure RecordedStep where
  setup : Bool
  concurrent : Bool
  differentResponses : Bool
  thorough : Bool
  observers : List (String × Bool × Bool)

structure ExampleStep where
  hasResponse : Bool
  views : List String

/--
Every scenario starts at the initial model. Show the written steps and mark setup. Preserve structured inputs omitted from the title, with their original JSON. Display observations before and after each individual action or event. Label the model's answer “Expected response” in scenarios and decision tables. The actual response comes from the driver.

In HTML, show each written scenario as a table with expandable step details. Reserve sequence diagrams for the scenario builder. Show setup separately. Keep simultaneous actions together. Never infer an order or a reply. Include observed changes and let readers inspect the details. Only report an unchanged observation when both views are available and equal. A link to a specific step must reveal the corresponding table row.

Give each observed resource with a lifecycle or a handle as its identity a persistent column. Treat a list reported directly by an observer like a list in a field of its view. Follow each resource's declared key, even when the list changes order. Order columns by first appearance, including resources created during the scenario. Show opening balances, changed values and removals. Leave cells blank when the observation is unavailable. Keep the full expected response available when the table summarises it.

After a group, consider every model the requests can leave. Resume predictions
as soon as they agree. Compare the before and after values of each observer
separately. Setup omits views. Quick steps omit slow observers.
-/
@[rule "Show an individual expected response only when every possible order agrees. Publish only observer views that agree across all orders."]
def exampleContents (step : RecordedStep) (shown : ExampleStep) : Prop :=
  shown.hasResponse = (!step.concurrent && !step.differentResponses)
    ∧ shown.views
      = if !step.setup then
          (step.observers.filter fun (_, slow, agrees) => agrees && (step.thorough || !slow)).map
            Prod.fst
        else
          []

#guard (rules_for% [exampleContents]).permits
  ⟨
    false,
    true,
    true,
    false,
    [("owner", false, false), ("count", false, true), ("slow", true, true)]
  ⟩
  ⟨false, ["count"]⟩
#guard (rules_for% [exampleContents]).permits ⟨false, false, false, true, [("owner", false, false)]⟩
  ⟨true, []⟩

structure Participant where
  role : String
  name : Option String
deriving DecidableEq

structure Notification where
  recipient : Participant
  message : String
deriving DecidableEq

structure Interaction where
  system : String
  requester : Option Participant
  notifications : List Notification
deriving DecidableEq

structure InteractionSource where
  step : RecordedStep
  expected : Option Interaction

/--
A participant has a business role and, when known, a name. In sequence diagrams, use one lane for each distinct role and name pair. Keep the system in a separate lane. Never infer participants from prose or from changes in a record.

The optional participants declaration names the system. Consult its requester function only for actions.
Never attribute an event to a requester, even if a general requester function supplies one.
Its notification function takes one announcement and returns its recipient and message. Authors can check these values in scenarios. The original announcements remain the evidence for comparison with the driver. An unknown actual announcement list does not establish delivery.

In sequence diagrams, draw each request towards the system and its expected response back towards the requester. In scenario tables, show the requester with the action and expected notifications with the expected response. For an event without a requester, such as time passing, show the event without inventing a sender. Show each notification from the system to its recipient. Preserve repetitions and announcement order. The order of the response relative to the announcements is unspecified.

In the shared publication data, include interaction with system, requester and notifications for each predictable business step with declared participants. Each notification contains recipient and message. Each participant contains role and an optional name. Omit interaction for setup, simultaneous groups, and steps with differing responses or notifications. Without a declaration omit participant details.
-/
@[rule "A predictable interaction must identify the requester, if any, and preserve the recipients and order of all expected notifications."]
def interaction (source : InteractionSource) (shown : Option Interaction) : Prop :=
  shown
    = if source.step.setup || source.step.concurrent || source.step.differentResponses then
        none
      else
        source.expected

private def reminders : InteractionSource := {
  step := ⟨false, false, false, true, []⟩
  expected :=
    some ⟨
      "Appointments",
      none,
      [⟨⟨"Customer", some "Jane"⟩, "Reminder"⟩, ⟨⟨"Customer", some "Omar"⟩, "Reminder"⟩]
    ⟩
}

private def interactions := rules_for% [interaction]
#guard interactions.permits reminders reminders.expected
#guard ! interactions.permits reminders
  (reminders.expected.map fun x => { x with notifications := x.notifications.reverse })
#guard ! interactions.permits reminders
  (reminders.expected.map fun x => { x with requester := some ⟨"Customer", some "Jane"⟩ })
#guard [
    { reminders.step with setup := true }, { reminders.step with concurrent := true },
    { reminders.step with differentResponses := true }
  ].all fun step =>
  interactions.permits { reminders with step } none
    && ! interactions.permits { reminders with step } reminders.expected

#guard Id.run do
  let .ok stories := Courses.rulebook.examples
    | return false
  let steps : String → Option (List Lean.Json) := fun title => do
    let story ← stories.find? (·.getObjValD "title" == .str title)
    (story.getObjValAs? (List Lean.Json) "steps").toOption
  let some [setup, invite, duplicate, _] := steps "Invite the same learner again"
    | return false
  let some [group, later] := steps "Two administrators add seats at the same time"
    | return false
  let route := invite.getObjValD "interaction"
  return [setup, group].all (·.getObjVal? "interaction" |>.toOption.isNone)
    && (later.getObjVal? "interaction").isOk && (later.getObjVal? "response").isOk
    && (duplicate.getObjValD "interaction").getObjValD "notifications" == .arr #[]
    && route.getObjValD "system" == .str "Online courses"
    && (route.getObjValD "requester").getObjValD "role" == .str "Team administrator"
    && route.getObjValD "notifications"
      == Lean.toJson [Reglur.Notification.mk ⟨"Learner", none⟩ "Course invitation"]

structure Contents where
  ancestors : List String
  available : List String

@[rule "When the rulebook includes a domain model, it must appear first in the contents and in the book."]
def domainFirst (hasDomain : Bool) (first : String × String) : Prop :=
  hasDomain = true → first = ("Domain model", "Domain model")

#guard (rules_for% [domainFirst]).permits true ("Domain model", "Domain model")
#guard ! (rules_for% [domainFirst]).permits true ("Domain model", "Actions")

/--
Keep all sections in the contents. Within each section, show parent chapters before their children. Use A for actions, E for events, S for scenarios, R for rules, L for laws, C for checks and P for proofs. Start each sequence at 01. Keep the same numbers in every chapter view. Link requirements and evidence in both directions, including across chapters.
-/
@[rule "For an unavailable section, Reglur must open the nearest enclosing chapter that contains it. If none does, Reglur must open the whole book."]
def destination (scope : Contents) (target : Option String) : Prop :=
  target = scope.ancestors.find? scope.available.contains

structure Visibility where
  selected : List String
  whole : Bool
  owner : Option String
  provedOwners : List String

/--
A chapter view includes all its descendants. Show each check under its source requirement. Show each example in its own chapter. A link from an example to a rule does not change the chapter of the example. Show shared items only in the whole book.
-/
@[rule "A proof must appear in its own chapter and in each view that shows a requirement it proves."]
def visible (scope : Visibility) (included : Bool) : Prop :=
  included
    = (scope.whole || scope.owner.any scope.selected.contains
      || scope.provedOwners.any scope.selected.contains)

/--
The HTML fragment for a chapter is #chapter- followed by the URL-encoded qualified name. Append / and the section or item code for a destination in that chapter. In the whole book, use #whole or just # and the code. If the destination is outside the current chapter, select its first owning chapter in contents order. If no chapter owns the destination, open the whole book.
-/
@[rule "If the destination is visible, the evidence link must keep the current view."]
def follow (input : Option String × Bool × List String) (destination : Option String) : Prop :=
  destination = if input.1.isNone || input.2.1 then input.1 else input.2.2.head?

/--
Read the JSON object in the script element with id book. Each catalog item has a qualified id and a kind. Declarations have name, description and chapter. A null chapter indicates a shared declaration.

Group rules and laws by chapter. Show shared items first. Show each parent before its children. Sort siblings in Lean name order. Within each chapter, use Lean NameMap iteration order separately for rules, invariants, and transitions. Keep actions, scenarios, and proofs in declaration order in the catalog. Keep checks in selection order.

Use the same index for checks and checkSources. Match each example to the scenario at the same position. Do not match by title.
-/
@[rule "Each check must link to the source at the same position, even if titles repeat."]
def checkIndex (input : List String × List (Option String)) (pairs : List (String × Option String))
    : Prop :=
  input.1.length = input.2.length ∧ pairs = input.1.zip input.2

@[rule "Each link under Checked by must show the check's title, even when it repeats the requirement."]
def checkTitle (selected shown : String) : Prop := shown = selected

#guard ! (rules_for% [checkTitle]).permits "The total never decreases." "Driver check"

/--
For a requirement, print the elaborated function. For a proof, print the theorem type. Use the book namespace and a line width of 88. In refs, pair each end offset with the qualified declaration name. Count UTF-16 code units from zero. Include line breaks. Store each referenced helper definition once. Follow the printed references in each helper until no new definitions remain.
-/
@[rule "Each reference offset must equal the UTF-16 length of the text through the end of the reference."]
def referenceEnd (throughTerm : String) (offset : Nat) : Prop :=
  offset = Lean.String.utf16Length throughTerm

/--
On the original source, show the type Lean infers for a local name or expression in its own scope. Include binders and uses, even when a nested binder has the same spelling. For a named declaration, include its qualified name and available documentation. Keep explanations of notation and links to the domain or definition.

Each entry in hovers gives the start, exclusive end, declaration name and type. Use UTF-16 offsets. An empty name indicates no named declaration. Look up documentation by qualified name in hoverDocs. On hover or keyboard focus, use the innermost matching range. Never infer a declaration from spelling alone. For source samples without compiler information, explain only the syntax.
-/
@[rule "If several terms contain the same token, the tooltip must describe the innermost term with type information."]
def hover (innerFirst : List (Option String)) (shown : Option String) : Prop :=
  shown = innerFirst.findSome? id

#guard (rules_for% [hover]).permits [some "Json", some "String → Json"] (some "Json")
#guard ! (rules_for% [hover]).permits [some "String → Json", some "Json → String → Json"]
  (some "Json → String → Json")

/--
The first control belongs to the source name and the second to its
tooltip. Keep the name operable by mouse and keyboard, even when there
is no preview. Links to the domain model remain available in the tooltip.
-/
@[rule "Only the name in the source should expand or collapse its definition."]
def definitionToggle (expanded : Bool) (controls : DisclosureChange × Option DisclosureChange)
    : Prop :=
  controls = (if expanded then .collapse else .expand, none)

#guard (rules_for% [definitionToggle]).permits false (.expand, none)
#guard (rules_for% [definitionToggle]).permits true (.collapse, none)
#guard ! (rules_for% [definitionToggle]).permits true (.collapse, some .collapse)

/--
Select any occurrence to open or close the definition for all of them.
Use Lean’s qualified name to distinguish declarations with the same spelling.
Each source block, including a nested definition, has its own expansions.
-/
@[rule "Within a source block, all uses of the same declaration must share one definition and show the same expansion state."]
def sharedDefinition (uses : List Lean.Name) (view : List Bool × List Lean.Name) : Prop :=
  let (expanded, definitions) := view
  definitions.Nodup ∧ definitions ⊆ uses ∧ expanded = uses.map definitions.contains

#guard Id.run do
  let permits := (rules_for% [sharedDefinition]).permits [`A.refuse, `B.refuse, `A.refuse]
  return permits ([true, false, true], [`A.refuse]) && permits ([false, false, false], [])
    && ! permits ([true, false, false], [`A.refuse])
    && ! permits ([false, false, false], [`C.refuse])
    && ! permits ([true, false, true], [`A.refuse, `A.refuse])

/--
On hover or keyboard focus, show the original type declaration inline.
Use Lean's resolved names for both domain fields and source expressions.
If the field has no type definition in the book, show the enclosing structure
when available. For example, `Requirement.kind` shows `Authoring.Kind` and
`RelationshipDefinition.source` shows `RelationshipDefinition`.

Keep the preview open while the pointer moves onto it. Make the domain link
in the preview usable. Keep the link on the source token for keyboard users.
-/
@[rule "A field preview must show its type definition when available. Otherwise, it must show the available enclosing structure."]
def typePreview (available : Option String × Option String) (shown : Option String) : Prop :=
  shown = (available.1 <|> available.2)

#guard (rules_for% [typePreview]).permits (some "Kind", some "Requirement") (some "Kind")
#guard (rules_for% [typePreview]).permits (none, some "RelationshipDefinition")
  (some "RelationshipDefinition")
#guard (rules_for% [typePreview]).permits (none, none) none

structure CodePreview where
  tokens : List (String × String)
  hasNestedTooltips : Bool

/--
Apply the source viewer's syntax highlighting to Lean signatures and
declarations. Keep the text intact, including whitespace and literals.
Leave explanations and navigation separate from the highlighted code.
-/
@[rule "A tooltip must highlight Lean code as in the source viewer without opening further tooltips inside the code."]
def tooltipHighlighting (source : List (String × String)) (preview : CodePreview) : Prop :=
  preview.tokens = source ∧ preview.hasNestedTooltips = false

#guard Id.run do
  let tokens := [("structure", "keyword"), (" ", ""), ("Publish", "type")]
  let permits := (rules_for% [tooltipHighlighting]).permits tokens
  return permits ⟨tokens, false⟩ && ! permits ⟨tokens, true⟩
    && ! permits ⟨[("structure Publish", "")], false⟩

/--
On hover or keyboard focus, give a short explanation from the declaration's
documentation. If it has none, use a glossary entry for that exact qualified
name when available. Never borrow an explanation from a different namespace.
-/
@[rule "A function tooltip must prefer the author's documentation to a glossary entry."]
def functionHelp (available : Option String × Option String) (shown : Option String) : Prop :=
  shown = (available.1 <|> available.2)

#guard (rules_for% [functionHelp]).permits (some "Author", some "Glossary") (some "Author")
#guard (rules_for% [functionHelp]).permits (none, some "Glossary") (some "Glossary")
#guard (rules_for% [functionHelp]).permits (none, none) none

/--
Label the disclosure “View source”. Show the author's declaration once.
Only if the original source is unavailable, show the checked statement instead.
-/
@[rule "When the source is available, show the original declaration without a second version of the code."]
def leanSource (available : Option String × String) (shown : List String) : Prop :=
  shown = [available.1.getD available.2]

#guard (rules_for% [leanSource]).permits (some "def limit := 5", "5") ["def limit := 5"]
#guard ! (rules_for% [leanSource]).permits (some "def limit := 5", "5") ["def limit := 5", "5"]
#guard (rules_for% [leanSource]).permits (none, "5") ["5"]

/--
In HTML, show the original Lean declaration with its path relative to the
source root. Use Lean's declaration range. Count each physical line once,
even when it wraps.
Use compiler references from the source for links in the source. Never reuse
offsets from the elaborated statement.
-/
@[rule "Only original source lines may carry a file path and line number."]
def sourceLines
    (source : Option (String × Nat × List String)) (shown : List (String × Nat × String))
    : Prop :=
  shown
    = match source with
      | none => []
      | some (file, first, lines) => lines.zipIdx first |>.map fun (line, i) => (file, i, line)

#guard (rules_for% [sourceLines]).permits
  (some ("Book/Rules.lean", 42, ["def limit : Nat :=", "  5"]))
  [("Book/Rules.lean", 42, "def limit : Nat :="), ("Book/Rules.lean", 43, "  5")]
#guard ! (rules_for% [sourceLines]).permits none [("Book/Rules.lean", 1, "5")]

/--
Give the author's `sourceLink` function the qualified declaration, relative
file path and inclusive line numbers. For a step, use the handler shown in the
source window. The author can choose a different repository for each file.
Use the returned HTTP or HTTPS address for the file name in HTML and the
print appendix. Keep the original text available offline. Leave the file
name plain if the author supplies no address. Never link generated code.
-/
@[rule "Each source file link must use the address the author supplies for the declaration’s original line range."]
def sourceLink
    (input : Option (String × Nat × List String) × Option String)
    (links : List (String × Nat × Nat × String))
    : Prop :=
  links
    = match input with
      | (some (path, first, _ :: rest), some url) => [(path, first, first + rest.length, url)]
      | _ => []

#guard (rules_for% [sourceLink]).permits
  (some ("Rules.lean", 7, ["def limit :=", "  5"]), some "https://code/r")
  [("Rules.lean", 7, 8, "https://code/r")]
#guard (rules_for% [sourceLink]).permits (some ("Rules.lean", 7, ["def limit := 5"]), none) []
#guard ! (rules_for% [sourceLink]).permits (none, some "https://code/r")
  [("Rules.lean", 1, 1, "https://code/r")]

/--
Lay out a lifecycle once in Lean. Include the same standalone SVG in the HTML and Typst data.
Arrange states in layers from the initial state. Give opposing arrows separate paths and keep their original directions.
Allow enough space for response labels and conditions. HTML adds interaction to the drawing. The printed diagram must not require a separate image file.
Show one initial marker and a shared end marker for the terminal states. On narrow screens and for complex graphs use the table. Mark starting and final states there and link each illustrated change to the first scenario step showing it.
-/
@[rule "The diagram and table must preserve the declared transitions in order. A shared end marker must not add a transition."]
def transitions (declared rows : List (String × String)) : Prop := rows = declared

/--
In the catalog put entities, relationships and lifecycles together in Lean NameMap order. A value or snapshot supplies types and collections, not a separate diagram item. An entity lists fields in declaration order. Use the field name for its key and split words for its label. Qualify “number” with the entity name. A lifecycle names its entity, field and state type. Record initial, terminal and edges with constructor names. A link to an illustrated edge uses #step-I-J, counting examples and steps from one.
-/
@[rule "To illustrate a transition, a step must show the same entity before and after the change."]
def illustratesChange
    (edge : String × String) (observations : (String × String) × (String × String))
    : Prop :=
  observations.1.1 = observations.2.1 ∧ observations.1.2 = edge.1 ∧ observations.2.2 = edge.2

/--
A relationship names the qualified source and target types, with perSource and perTarget bounds. Record the lower bound as min and the upper bound as max, using null for no maximum. A relationship may also appear as a referenced definition under the same id.
-/
@[rule "Reglur must order relationships by the earliest declared source field each predicate uses. Predicates that use no source field must come last."]
def sourceOrder (fields : List String × List String) (index : Nat) : Prop :=
  index = fields.1.findIdx fields.2.contains

namespace English
chapter "Reading checked statements" where
  description := "The title states the author's intent. The Lean statement determines the meaning. Reglur generates an English reading only if it can express the entire statement.\n\nThis book uses controlled English inspired by ASD-STE100. Name the subject. Use active verbs. Put each condition before its result. Give each sentence one purpose. Use the same term for the same concept. Use a table for alternatives.\n\nUse “must” for an obligation and “must not” for a prohibition. Define a term by its meaning. State what a proof establishes. Describe the circumstances and expected result of an example. These conventions do not imply full ASD-STE100 compliance."

/--
In HTML, a collapsed rule or law shows its number, title and any law label. Expand it to read the notes, samples, generated requirements and evidence. Select “View source” inside the expanded item to reveal the declaration, even when there is no generated reading.

Show inferred parameter types on hover or focus, including inside expanded definitions. Keep explicit annotations in the original text.

This example shows the types of both the request and its effect.

```lean
fun (request : Request) (effect : Effect) => …
```
-/
@[rule "The Lean view must show the type of each function parameter."]
def parameterTypes (checked : List String) (shown : List String) : Prop := shown = checked

/--
In both editions, use the same inlineCodePattern to mark code in titles and explanatory prose. Match explicit backtick spans before individual names. Remove only the enclosing backticks. Recognise qualified names, identifiers with underscores or mixed case, annotations, command options, primitive types and literals. Leave surrounding punctuation in the body font. Never apply this pattern inside a fenced example.

In domain tables, use monospace for field types, relationship endpoint types and lifecycle values. Use the body font for field labels and column headings.

In generated readings and decision tables, use monospace for numbers, enumeration values and literal strings. Give inline values a subtle background and a thin border in both light and dark themes. Use the readable label for an enumeration value. Keep the spelling, case and spaces of a string. Include the double quotes and escape special characters as in JSON. Distinguish the two by their types, even when both have the same JSON representation in an example.
-/
@[rule "Literal strings must have double quotes. Enumeration values must not have quotes."]
def literal (labelAndIsString : String × Bool) (displayed : String) : Prop :=
  displayed
    = if labelAndIsString.2 then (Lean.Json.str labelAndIsString.1).compress else labelAndIsString.1

/--
Count nonempty words separated by spaces. Include each word in a domain name. Check each generated bullet separately. Exclude headings and table cells. If a reading exceeds the limit, use a shorter complete reading or show Lean. Never remove a condition or shorten a domain name to fit.

In Reglur's own book, the same limit applies to sentences in rule, law, proof and example titles. End each title with a full stop. Separate sentences with a full stop and a space. Other books can choose their own title style.
-/
@[rule "Each generated requirement sentence must contain at most 25 words."]
def concise (sentences : List String) (withinLimit : Bool) : Prop :=
  withinLimit = sentences.all fun s => decide (((s.splitOn " ").filter (!·.isEmpty)).length ≤ 25)

/--
Put a condition or “For each” heading on its own line with a colon. Indent its requirements and decision table together, including a single sentence. Align the next heading, including “Otherwise”, with the preceding heading. Leave unconditional statements at the original level. Use the clause structure, not punctuation in the English text, to determine the scope.
-/
@[rule "Reglur must indent the statements under a heading by one level."]
def indentation (heading : String) (levels : Nat) : Prop :=
  levels = if heading.isEmpty then 0 else 1

/--
In the preview, action map and requirement, introduce a shared collection
once. List the conditions in their original order. Keep the scope of each
quantifier separate, even when two collections have the same displayed name.
-/
@[rule "When several conditions apply to each item in one collection, Reglur must show one heading followed by those conditions."]
def collectionHeading (input : String × List String) (groups : List (String × List String))
    : Prop :=
  input.2.length ≥ 2 → groups = [("For each " ++ input.1, input.2)]

#guard (rules_for% [collectionHeading]).permits ("relationship definition", ["Source", "Target"])
  [("For each relationship definition", ["Source", "Target"])]
#guard ! (rules_for% [collectionHeading]).permits ("relationship definition", ["Source", "Target"])
  [
    ("For each relationship definition", ["Source"]),
    ("For each relationship definition", ["Target"])
  ]

/--
In “For each” headings, expand the entity to show its fields, types and identity in declaration order. Use the same labels as the domain diagram. In a transition, expand a calculated value in the sentence that compares it. Show the checked definition. Define the value rather than instructing the reader to calculate it. Use “The number of …” for a count and “The sum of …” for a sum of natural numbers. Name the collection and, for a sum, the field contributed by each entry. Count repeated entries. An empty list gives zero. Do not describe a filtered list as the entire collection.

Use the declaration selected by Lean. Two terms with the same spelling can have different meanings. If the calculation is unsupported, show its Lean definition without guessing a formula.
-/
@[rule "The explanation of a term must use the declaration that the statement refers to."]
def termSource (reference : Lean.Name) (expanded : Lean.Name) : Prop := expanded = reference

/--
In a condition such as “If the request is accepted”, let the reader expand the defined term in place. Use the exact declaration referenced by the condition. Keep the requirements in view. Offer the checked Lean definition and its own references. A plain input field has no definition to expand.

End each expandable term with a chevron. Point it down when collapsed and up when expanded. Open and close the explanation smoothly unless the reader prefers reduced motion.

For membership in a fixed list or a disjunction of equality tests, name the responses in declaration order. Require the same request's expected response and ordinary equality throughout. If any branch is unsupported, show the definition without a partial list.
-/
@[rule "The explanation of acceptance must list all permitted responses or show the definition without a partial list."]
def acceptance (alternatives : List (Option String)) (shown : Option (List String)) : Prop :=
  shown = alternatives.mapM id

/--
Expand “expected response” inside the explanation of acceptance. Read the response definition itself, without a particular rule's restriction on the requested status. Include missing records, refusals and successes. Show conditions in decision order. If the full decision cannot be read, offer the Lean definition instead.
-/
@[rule "The first matching condition must determine the expected response."]
def expectedResponse (rows : List (Bool × String)) (response : Option String) : Prop :=
  response = (rows.find? Prod.fst).map Prod.snd

structure Translation where
  recognised : List (Option String)

/--
For lists, recognise length limits, unique field values, inclusion, membership tests, retained fields and appended records. For records, recognise conditional field values, related records and optional limits. For changes, recognise persistent flags, unchanged views, updates and paired transfers. Preserve the direction of each implication and the scope of each quantifier. Name a checked predicate on a field without guessing its definition.
-/
@[rule "If Reglur cannot express every obligation in English, it must show the Lean statement without a partial reading."]
def complete (statement : Translation) (reading : Option (List String)) : Prop :=
  reading = statement.recognised.mapM id

@[rule "Swapping a field and a literal in an equality must preserve the reading."]
def symmetricEquality (original : Option String) (reversed : Option String) : Prop :=
  reversed = original

private def reversedUnstarted (run : Execution.Run) : Prop :=
  .notRun = run.status → 0 = run.completedStepCount

run_meta do
  let read := fun name => do
    let some value := (← Lean.getConstInfo name).value?
      | failure
    let reading ← Reglur.Reading.describe "invariant" value
    return reading.map fun clauses => (Lean.toJson clauses).compress
  let original ← read ``Execution.unstarted
  let reversed ← read ``reversedUnstarted
  unless original.isSome && (rules_for% [symmetricEquality]).permits original reversed do
    throwError "swapping equality operands changed the reading"

/--
For a transition of the form ∀ x ∈ before.codes, x ∈ after.codes, require the same List field on both sides. A reversed implication is not preservation. This permits additions, reordering and duplicates. It says nothing about the identity or uniqueness of individual entries.
-/
@[rule "If each original entry must occur in the new list, the reading must not require equal lists."]
def inclusion (field : String) (sentence : String) : Prop :=
  sentence = s!"Every entry in the original {field} list must also occur in the new {field} list."

/--
For natural numbers, read after.field ≤ before.field as “must not increase”. Read before.field ≤ after.field as “must not decrease”. Both permit equality. Equality means the field must stay the same. A match on selected fields places no restriction on the other fields. The order and number of entries can change. One new entry can match several original entries.
-/
@[rule "For each original entry, the new list must contain a match on the selected fields at any position."]
def retained (original : List (List String)) (result : List (List String)) : Prop :=
  ∀ fields ∈ original, ∃ entry ∈ result, entry = fields

example : retained [["Main"], ["Main"]] [["Main"]] := by simp [retained]

#guard Id.run do
  let .ok catalog := (Lean.Json.parse Courses.rulebook.catalog).bind Lean.Json.getArr?
    | return false
  let some kept :=
      catalog.find? (·.getObjValD "id" == .str (``Courses.Enrolment.History.kept).toString)
    | return false
  let .ok [clause] := kept.getObjValAs? (List Lean.Json) "reading"
    | return false
  let .ok [text] := clause.getObjValAs? (List String) "requirements"
    | return false
  return (rules_for% [inclusion]).permits "codes" text

private def reversedCodes (before after : Courses.Invitations) : Prop :=
  ∀ code ∈ after.codes, code ∈ before.codes

run_meta do
  let some value := (← Lean.getConstInfo ``reversedCodes).value?
    | failure
  unless (← Reglur.Reading.describe "transition" value).isNone do
    throwError "reversed membership was read as preservation"

structure Branch where
  condition : Bool
  response : String
deriving DecidableEq

/--
For nested if expressions retain the order of conditions and include the final Otherwise response. For matches specialise by constructor, including missing records, before assigning a response. Do not silently drop an outer guard.
-/
@[rule "In a decision table, the response must match the first applicable row from the top."]
def priority (rows : List Branch) (response : Option String) : Prop :=
  response = (rows.find? (·.condition)).map (·.response)

open Lean

structure Alternatives where
  states : List String
  permitted : List String

/--
Read a match on a looked-up record by treating absence separately. For a present record, specialise the match for each current state and each requested state allowed by the enclosing condition. Use constructor order, not the order of the patterns. Keep the condition on the table. Where one combination needs an extra test, put the more specific row first. For two lookups, combine missing cases only if they have the same answer.
-/
@[rule "For each current state, the table must list all permitted requested states in constructor order."]
def combinations (input : Alternatives) (rows : List (String × String)) : Prop :=
  rows
    = input.states.flatMap fun current =>
      (input.states.filter input.permitted.contains).map (current, ·)

@[rule "Each requested state in the table must satisfy the condition above the table."]
def allowedRow (input : Alternatives) (pair : String × String) : Prop := pair.2 ∈ input.permitted

@[evidence "Every pair in the filtered table contains a permitted requested state."]
theorem guarded
    (input : Alternatives) (rows : List (String × String)) (ok : combinations input rows)
    (pair : String × String) (shown : pair ∈ rows)
    : allowedRow input pair := by
  unfold combinations at ok
  rw [ok] at shown
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.contains_iff_mem] at shown
  obtain ⟨_, _, _, ⟨_, allowed⟩, rfl⟩ := shown
  exact allowed

private def readings (catalog : String) : Json := Id.run do
  let .ok entries := (Json.parse catalog).bind Json.getArr?
    | return .null
  return Json.mkObj (entries.toList.filterMap fun e =>
    if (e.getObjVal? "reading").isOk then
      some ((e.getObjValAs? String "id").toOption.get!, e.getObjValD "reading")
    else
      none)

#guard Id.run do
  let data := readings Courses.rulebook.catalog
  let .ok [first, other] := data.getObjValAs? (List Json) "Courses.Orders.Payment.statusOnly"
    | return false
  let meaning := first.getObjValD "meaning"
  let .ok responses := meaning.getObjValAs? (List String) "responses"
    | return false
  let .ok rows := meaning.getObjValAs? (List Json) "responseTable"
    | return false
  let answers := rows.map fun row => row.getObjValD "response"
  return meaning.getObjValD "declaration" == .str "Courses.Orders.Payment.Request.accepted"
    && answers.head? == some (.str "“Missing”") && answers.contains (.str "“Not submitted”")
    && answers.contains (.str "“Submitted”") && answers.contains (.str "“Paid”")
    && other.getObjValD "meaning" == .null
    && (rules_for% [acceptance]).permits [some "“Submitted”", some "“Paid”"] (some responses)

private def paymentRows : Option (List (String × String)) := do
  let data := readings Courses.rulebook.catalog
  let [clause] ← (data.getObjValAs? (List Json) "Courses.Orders.Payment.decision").toOption
    | none
  guard (clause.getObjValD "when" == .str "If the requested status is not “Draft”")
  let first :: rows ← (clause.getObjValAs? (List Json) "decisions").toOption
    | none
  guard (first.getObjValD "condition" == .str "No order has the specified order number")
  rows.mapM fun row => do
    let text ← (row.getObjValAs? String "condition").toOption
    let ["The current status is ", current, " and the requested status is ", target, ""] :=
        (text.replace "”" "“").splitOn "“"
      | none
    return (current, target)

#guard paymentRows.any fun pairs =>
  let states : Alternatives := ⟨["Draft", "Submitted", "Paid"], ["Submitted", "Paid"]⟩
  letI : Decidable (combinations states pairs) := by unfold combinations; infer_instance
  decide (combinations states pairs)

structure RecordChange where
  earlier : List String
  entry : String

/--
Use “exactly one at the end” only for equality with the old list followed by a single record.
Check that the number equals the previous length plus one. Check each copied field against the request.
Equality of mapped tuples preserves the key sequence and the named fields, not every field.

For paired changes, match records by key. Read new + amount = old as a decrease.
Read new = old + amount as an increase. Keep the Otherwise branch. For a conditional
update, name the changed field and the fields and collections that stay the same.
For example, submitting a course order changes its status and preserves its seats.
-/
@[rule "After an append, the list must contain the original entries in order followed by exactly one new record."]
def appended (change : RecordChange) (result : List String) : Prop :=
  result = change.earlier ++ [change.entry]

/--
Read equality with a single record followed by the old list as an insertion at the front. Name every field copied from the request and distinguish the response returned for this request. Check each source against the corresponding field, including inherited inputs. If a field is calculated or comes from an unrecognised source, show Lean for the whole statement.
-/
@[rule "After an insertion at the start, exactly one new record must precede the original entries in their original order."]
def prepended (change : RecordChange) (result : List String) : Prop :=
  result = change.entry :: change.earlier

structure RepeatRequest where
  comparisons : List Bool
  originalResponse : String
  conflictResponse : String
  before : String

/--
For a decision paired with equality of the before and after views, state that the view stays the same for both outcomes. List only the fields compared with the original record. The original response may itself be a refusal. Do not infer a comparison of the reference from the fact that it identifies the record.
-/
@[rule "The view must stay the same. If all compared fields match, the system must return the original response. Otherwise, it must report a conflict."]
def repeated (request : RepeatRequest) (responseAndView : String × String) : Prop :=
  responseAndView.2 = request.before
    ∧ responseAndView.1
      = if request.comparisons.all id then request.originalResponse else request.conflictResponse

/--
Nodup on a mapped field means that the field values are unique. Distinguish membership
in the same record from a match in another collection. If a missing maximum defaults to
the minimum, compare the bounds only when the maximum exists.

For response ≠ refusal → condition, a failed condition requires refusal. A refusal does
not imply that the condition failed. For two choices, distinguish an empty list, both
choices together and each choice alone.

Each reading contains ordered clauses. When conditions share a quantifier, read the
ordered groups instead of the flat requirements. Each heading applies only to its own
lines. A null reading means that only the Lean statement is available.
-/
@[rule "If the condition holds, at least one record must match. Otherwise, there must be no matches. Each match must satisfy the comparison."]
def related (condition : Bool) (matchesFound : List Bool) : Prop :=
  (condition = true ↔ matchesFound ≠ []) ∧ ∀ agrees ∈ matchesFound, agrees = true

-- Check the actual reading of the run verdict against the checked statement,
-- including combinations where more than one condition is true.
private def rows (catalog : Array Json) : Except String (List (String × String)) := do
  let some item := catalog.find? (·.getObjValD "id" == .str (``Execution.verdict).toString)
    | throw "missing verdict"
  let [clause] ← item.getObjValAs? (List Json) "reading"
    | throw "expected a verdict table"
  (← clause.getObjValAs? (List Json) "decisions").mapM fun row => do
    return (← row.getObjValAs? String "condition", ← row.getObjValAs? String "response")

/--
In the Lean editor, preview a rule, invariant or transition as soon as its declaration is available. Use two backticks before the name so Lean resolves it in the current namespace.

```lean
#eval Reglur.preview ``Execution.verdict
```

Show the title and the complete generated reading. Indent each condition's consequences. Include calculated meanings and response alternatives when available. If there is no complete reading, say so and show the checked Lean expression with parameter types. Reject a declaration without a requirement attribute. A preview needs no assembled rulebook, driver or scenario.
-/
@[rule "The editor preview must show the same decision rows as the published rule, in the same order."]
def previewRows (published : List (String × String)) (preview : List String) : Prop :=
  preview = published.map fun (condition, response) => condition ++ " → " ++ response

/--
In an invariant, start with `requirement% book ""`. Offer only entities in this snapshot that have both an enumeration and a natural number field. Let the author choose the entity, enumeration field, constructor and numeric field in order. Leave the number for the author.

```lean
@[invariant "Closed accounts hold no money"]
def closedAccountsAreEmpty (book : Ledger) : Prop :=
  requirement% book "For each account with status Closed, the balance must be 0."
```

For a single record, offer “If the … is …” instead of quantifying over a collection. In both forms, “must be” requires equality and “must not be” forbids equality. The condition limits both obligations. A single record can also compare two different natural number fields of the same declared type. Keep distinct type aliases separate when offering comparisons.

With two views of the same type, offer unchanged fields. For natural number fields and named totals or counts, also offer “must not increase” and “must not decrease”. The first view is the original one.

With an input record and an enumeration response, use the input field's values for the condition. Offer only response values for the obligation. “Must be” selects a response. “Must not be” excludes it without choosing a replacement. Neither constrains the response when the condition is false.

```lean
requirement% run "If the status is Passed, the completed step count must be the planned step count."
requirement% before after "The total must stay the same."
requirement% result status "If the finding is Interrupted, the response must be Cut short."
```

Match the displayed names, including spaces and case. Reject unfinished sentences, unknown names and ambiguous matches. Never select the first of several meanings. For a collection, quantify over every matching entity. Read the result back using the same condition and obligation as a handwritten requirement.
-/
@[rule "A completed sentence must identify exactly one meaning in the current domain."]
def uniqueMeaning (matchesFound : Nat) (accepted : Bool) : Prop := accepted = (matchesFound == 1)

def checkPreview (catalog : String) : MetaM Unit := do
  let .ok published := (Json.parse catalog).bind Json.getArr? |>.bind rows
    | throwError "missing published verdict"
  let text ← Reglur.preview ``Execution.verdict
  let lines :=
    (text.pretty.splitOn "\n").filterMap fun line =>
      if line.contains " → " then some line.trimAscii.toString else none
  unless (rules_for% [previewRows]).permits published lines do
    throwError "the editor preview disagrees with the published verdict"
  let some [reading] ←
      Reglur.Reading.describe "rule" (← getConstInfo ``Validation.accept).value?.get!
    | throwError "missing domain acceptance conditions"
  let collections := reading.groups.filter (!·.heading.isEmpty)
  let conditions := collections.flatMap (·.lines)
  let groups := collections.map fun g => (g.heading, g.lines)
  unless conditions.length == 4
      && (rules_for% [collectionHeading]).permits ("relationship definition", conditions) groups do
    throwError "the four relationship conditions must share one heading"
  let preview ← Reglur.preview ``Validation.accept
  unless (preview.pretty.splitOn "For each relationship definition:").length == 2 do
    throwError "expected one relationship heading in the editor preview"

private def checkTitle (title : String) : Except String Unit := do
  unless title.endsWith "." do
    throw "the title needs a final full stop"
  let sentences := (title.dropEnd 1).toString.splitOn ". "
  for sentence in sentences do
    if sentence.trimAscii.isEmpty then throw "the title contains an empty sentence"
    unless (rules_for% [concise]).permits [sentence] true do
      throw s!"more than 25 words in: {sentence}"

#guard (checkTitle "The view must stay the same. The response must match.").isOk
#guard !(checkTitle "The view must stay the same").isOk
#guard !(checkTitle ("Short. " ++ String.intercalate " " (List.replicate 26 "word") ++ ".")).isOk

def verify (catalog : Array Json) : Except String Unit := do
  for item in catalog do
    if ["rule", "invariant", "transition", "proof", "scenario"].contains
        (← item.getObjValAs? String "kind") then
      let title ← item.getObjValAs? String "title"
      if let .error reason := checkTitle title then
        throw s!"{item.getObjValD "id"}: {reason}"
    let .ok clauses := item.getObjValAs? (List Json) "reading"
      | continue
    for clause in clauses do
      let groups ← clause.getObjValAs? (List Json) "groups"
      let grouped ← groups.mapM (·.getObjValAs? (List String) "lines")
      let sentences := (← clause.getObjValAs? (List String) "requirements") ++ grouped.flatten
      unless (rules_for% [concise]).permits sentences true do
        throw s!"long generated requirement in {item.getObjValD "id"}"
  let decisions ← rows catalog
  for finding in [Execution.Finding.neverStarted, .interrupted, .disagreement, .agreement] do
    for completed in [0, 1] do
      let conditions := [
        ("The finding is “Never started”", finding == .neverStarted),
        ("The finding is “Interrupted”", finding == .interrupted),
        ("The finding is “Disagreement”", finding == .disagreement),
        ("The completed step count is the planned step count", completed == 1),
        ("Otherwise", true)
      ]
      unless decisions.map Prod.fst == conditions.map Prod.fst do
        throw "unexpected verdict conditions"
      let branches := (decisions.zip conditions).map fun (d, c) => Branch.mk c.2 d.2
      for (status, word)
          in [
            (Execution.Status.notRun, "Not run"), (.cutShort, "Cut short"),
            (.failed, "Failed"), (.passed, "Passed"), (.running, "Running")
          ] do
        let output := some s!"“{word}”"
        letI : Decidable (priority branches output) := by unfold priority; infer_instance
        let result : Execution.Result := ⟨1, completed, finding⟩
        letI : Decidable (Execution.verdict result status) := by
          unfold Execution.verdict; infer_instance
        unless decide (priority branches output) == decide (Execution.verdict result status) do
          throw "the published verdict table changes the expected response"

end English
end ReglurSpec.Publication
