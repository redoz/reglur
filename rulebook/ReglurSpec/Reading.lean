import ReglurSpec.Validation
import Fixtures.Garden
import Fixtures.Library
import Fixtures.Warehouse

namespace ReglurSpec.Publication

structure RecordedStep where
  setup : Bool
  concurrent : Bool
  earlierGroup : Bool
  thorough : Bool
  observers : List (String × Bool)

structure ExampleStep where
  hasResponse : Bool
  views : List String

/-- Every example starts at the initial model. Show the written steps and mark setup. Preserve structured inputs omitted from the title, with their original JSON. Display observations before and after each ordinary action. Label the model's answer “Expected response” in examples and decision tables. The actual response comes from the driver. -/
@[rule "From the first concurrent group onwards, omit expected responses and views. Omit setup views and skip slow views on quick steps."]
def exampleContents (step : RecordedStep) (shown : ExampleStep) : Prop :=
  shown.hasResponse = (!step.concurrent && !step.earlierGroup) ∧
    shown.views = if shown.hasResponse && !step.setup then
      (step.observers.filter fun o => step.thorough || !o.2).map Prod.fst else []

structure Contents where
  ancestors : List String
  available : List String

/-- Group by section and then by chapter in parent-first order. Assign numbers across the book, starting at 01 for each of A (action), R (rule), L (law), E (example), C (check) and P (proof). Preserve these numbers when narrowing the scope. Keep cross-chapter evidence links in both directions. -/
@[rule "Keep the contents stable. For an unavailable section open the nearest enclosing chapter that contains it, otherwise the whole book."]
def destination (scope : Contents) (target : Option String) : Prop :=
  target = scope.ancestors.find? scope.available.contains

structure Visibility where
  selected : List String
  whole : Bool
  owner : Option String
  provedOwners : List String

/-- In a chapter include that chapter and every descendant. Show a check under its source requirement. Show an example under its own chapter, not every chapter it illustrates. For a proof also include the chapters of the requirements it proves. Show shared items only in the whole book. -/
@[rule "Include a proof in its own chapter and wherever the reader can see a requirement it proves"]
def visible (scope : Visibility) (included : Bool) : Prop :=
  included = (scope.whole || scope.owner.any scope.selected.contains ||
    scope.provedOwners.any scope.selected.contains)

/-- The HTML fragment for a chapter is #chapter- followed by the URL-encoded qualified name. Append / and the section or item code for a destination there. In the whole book use #whole or just # and the code. Within a chapter, stay there if the destination is visible; otherwise select its first owning chapter in contents order or the whole book. -/
@[rule "Keep the current chapter when following a visible evidence link"]
def follow (input : Option String × Bool × List String) (destination : Option String) : Prop :=
  destination = if input.1.isNone || input.2.1 then input.1 else input.2.2.head?

/-- Read the JSON object in the script element with id book. Each catalog item has a qualified id and kind. Declarations have name, description and chapter (null for shared). Group rules and laws by chapter, shared first, then parent before children with siblings in Lean name order. Within a chapter use Lean NameMap iteration order for rules, then separately for invariants and transitions. Keep action, scenario and proof declaration order; keep check selection order. Index checks and checkSources together, and pair the nth example with the nth scenario, never by title. -/
@[rule "Link every selected check to its source declaration by position, including when titles repeat"]
def checkIndex (input : List String × List (Option String)) (pairs : List (String × Option String)) : Prop :=
  input.1.length = input.2.length ∧ pairs = input.1.zip input.2

/-- Pretty-print the elaborated function for a requirement and the theorem type for a proof in the book namespace, at width 88. In refs pair the end of each printed reference with its qualified declaration name. Count UTF-16 code units from zero, including line breaks. Store a referenced helper definition once, following its printed references transitively. -/
@[rule "Measure each reference at the end of the printed term in browser coordinates"]
def referenceEnd (throughTerm : String) (offset : Nat) : Prop :=
  offset = Lean.String.utf16Length throughTerm

/-- Show one initial marker and a shared end marker for the terminal states. On narrow screens and for complex graphs use the table. Mark starting and final states there and link each illustrated change to the first example step showing it. -/
@[rule "Preserve the declared transitions in order. Drawing a shared end marker must not add a transition."]
def transitions (declared rows : List (String × String)) : Prop :=
  rows = declared

/-- In the catalog put entities, relationships and lifecycles together in Lean NameMap order. A value or snapshot supplies types and collections, not a separate diagram item. An entity lists fields in declaration order. Use the field name for its key and split words for its label. Qualify “number” with the entity name. A lifecycle names its entity, field and state type. Record initial, terminal and edges with constructor names. A link to an illustrated edge uses #step-I-J, counting examples and steps from one. -/
@[rule "Link a change of state only when the observations concern the same identity"]
def illustratesChange (edge : String × String)
    (observations : (String × String) × (String × String)) : Prop :=
  observations.1.1 = observations.2.1 ∧ observations.1.2 = edge.1 ∧ observations.2.2 = edge.2

/-- A relationship names the qualified source and target types, with perSource and perTarget bounds. Record the lower bound as min and the upper bound as max, using null for no maximum. A relationship may also appear as a referenced definition under the same id. -/
@[rule "Order relationships by the first source field in declaration order used in the predicate. Put predicates using no source field last."]
def sourceOrder (fields : List String × List String) (index : Nat) : Prop :=
  index = fields.1.findIdx fields.2.contains

namespace English
chapter "Reading checked statements" where
  description := "Publish the author's title and the checked Lean statement together. Derive a reading from the entire elaborated expression when its meaning can be preserved. English helps a reviewer read the requirement. Lean decides what it means.\n\nUse controlled English inspired by ASD-STE100. Give each sentence one purpose. Use the same domain term for the same concept. Name the subject. Use active verbs and put a condition before its result. Use a table for alternatives. These conventions do not claim full ASD-STE100 compliance."

/-- Show parameter types in Lean functions, including functions inside an expanded definition. For example, write `fun (request : Request) (effect : Effect) => …`. Use the types from the checked expression. Locate references in the text with the annotations in place. -/
@[rule "Show the type of each function parameter in the Lean view."]
def parameterTypes (checked : List String) (shown : List String) : Prop :=
  shown = checked

/-- In generated readings and decision tables, use monospace for enumeration values and literal strings. Give inline values a subtle background and a thin border in both light and dark themes. Use the readable label for an enumeration value. Keep the spelling, case and spaces of a string. Include the double quotes and escape special characters as in JSON. Distinguish the two by their types, even when both have the same JSON representation in an example. -/
@[rule "Quote literal strings. Leave enumeration values unquoted."]
def literal (labelAndIsString : String × Bool) (displayed : String) : Prop :=
  displayed = if labelAndIsString.2 then (Lean.Json.str labelAndIsString.1).compress else labelAndIsString.1

/-- Generated requirements describe expected behaviour. Limit each descriptive sentence to 25 words. For this check count nonempty space-separated words, including words in domain names. Check each bullet separately. A heading or a table cell is not a sentence. If a reading exceeds the limit, use a shorter complete reading or show the Lean statement. Never remove a condition or shorten a domain name to fit. -/
@[rule "Keep generated requirements short without losing any part of the checked statement."]
def concise (sentences : List String) (withinLimit : Bool) : Prop :=
  withinLimit = sentences.all fun s => decide (((s.splitOn " ").filter (!·.isEmpty)).length ≤ 25)

/-- Put a condition or “For each” heading on its own line with a colon. Indent its requirements and decision table together, including a single sentence. Align the next heading, including “Otherwise”, with the preceding heading. Leave unconditional statements at the original level. Use the clause structure, not punctuation in the English text, to determine the scope. -/
@[rule "Indent the statements that depend on a heading by one level."]
def indentation (heading : String) (levels : Nat) : Prop :=
  levels = if heading.isEmpty then 0 else 1

/-- In “For each” headings, expand the entity to show its fields, types and identity in declaration order. Use the same labels as the domain diagram. In a transition, expand a calculated value in the sentence that compares it. Show the checked definition. For a list count, name the collection. For a sum of natural numbers, name the collection and the field added for each entry. Count repeated entries. An empty list gives zero. Do not describe a filtered list as the entire collection.

Use the declaration selected by Lean. Two terms with the same spelling can have different meanings. If the calculation is unsupported, show its Lean definition without guessing a formula. -/
@[rule "Explain a term in place using the declaration that the statement refers to."]
def termSource (reference : Lean.Name) (expanded : Lean.Name) : Prop :=
  expanded = reference

/-- In a condition such as “If the request is accepted”, let the reader expand the defined term in place. Use the exact declaration referenced by the condition. Keep the requirements in view. Offer the checked Lean definition and its own references. A plain input field has no definition to expand.

End each expandable term with a chevron. Point it down when collapsed and up when expanded. Open and close the explanation smoothly unless the reader prefers reduced motion.

For membership in a fixed list or a disjunction of equality tests, name the responses in declaration order. Require the same request's expected response and ordinary equality throughout. If any branch is unsupported, show the definition without a partial list. -/
@[rule "Explain acceptance with all the permitted responses, without leaving the rule."]
def acceptance (alternatives : List (Option String)) (shown : Option (List String)) : Prop :=
  shown = alternatives.mapM id

/-- Expand “expected response” inside the explanation of acceptance. Read the response definition itself, without a particular rule's restriction on the requested status. Include missing records, refusals and successes. Show conditions in decision order. If the full decision cannot be read, offer the Lean definition instead. -/
@[rule "Use the first matching condition to explain the expected response."]
def expectedResponse (rows : List (Bool × String)) (response : Option String) : Prop :=
  response = (rows.find? Prod.fst).map Prod.snd

structure Translation where
  recognised : List (Option String)

/-- Recognise uniqueness of projected fields, list inclusion and retained fields, conditional field values, related records, membership tests, optional limits, unchanged views, updates, paired transfers and appended records. Preserve the direction of every implication and quantifier. Existence alone must not become uniqueness. -/
@[rule "If any obligation cannot be expressed, show Lean directly. Never publish only the understood part."]
def complete (statement : Translation) (reading : Option (List String)) : Prop :=
  reading = statement.recognised.mapM id

/-- For a transition of the form ∀ x ∈ before.plots, x ∈ after.plots, require the same List field on both sides. A reversed implication is not preservation. This permits additions, reordering and duplicates. It says nothing about the identity or uniqueness of individual entries. -/
@[rule "Describe forward membership as inclusion, never as equality of the two lists"]
def inclusion (field : String) (sentence : String) : Prop :=
  sentence = s!"Every entry in the original {field} list must also occur in the new {field} list."

/-- In a transition, read after.field ≤ before.field for natural numbers as “must not increase”. Equality preserves the field. For lists, a requirement for each original entry to have a match with the same named fields does not preserve the other fields, the order or the number of entries. One new entry can witness several original entries. -/
@[rule "Preserving selected fields requires a match for every original entry, without requiring the same position"]
def retained (original : List (List String)) (result : List (List String)) : Prop :=
  ∀ fields ∈ original, ∃ entry ∈ result, entry = fields

example : retained [["Main"],["Main"]] [["Main"]] := by simp [retained]

#guard Id.run do
  let .ok catalog := (Lean.Json.parse Garden.rulebook.catalog).bind Lean.Json.getArr? | return false
  let lookup := fun (id : Lean.Name) => catalog.find? (·.getObjValD "id" == .str id.toString)
  let some kept := lookup ``Garden.Beds.History.kept | return false
  let some reverse := lookup ``Garden.Beds.History.reverseDirection | return false
  let .ok [clause] := kept.getObjValAs? (List Lean.Json) "reading" | return false
  let .ok [text] := clause.getObjValAs? (List String) "requirements" | return false
  letI : Decidable (inclusion "plots" text) := by unfold inclusion; infer_instance
  return decide (inclusion "plots" text) && reverse.getObjValD "reading" == .null

structure Branch where
  condition : Bool
  response : String
deriving DecidableEq

/-- For nested if expressions retain the order of conditions and include the final Otherwise response. For matches specialise by constructor, including missing records, before assigning a response. Do not silently drop an outer guard. -/
@[rule "Read a decision table from top to bottom. Require the response of the first matching row."]
def priority (rows : List Branch) (response : Option String) : Prop :=
  response = (rows.find? (·.condition)).map (·.response)

open Lean

structure Alternatives where
  states : List String
  permitted : List String

/-- Read a match on a looked-up record by treating absence separately. For a present record, specialise the match for each current state and each requested state allowed by the enclosing condition. Use constructor order, not the order of the patterns. Keep the condition on the table. Where one combination needs an extra test, put the more specific row first. For two lookups, combine missing cases only if they have the same answer. -/
@[rule "List current states first and only the permitted requested states within each current state"]
def combinations (input : Alternatives) (rows : List (String × String)) : Prop :=
  rows = input.states.flatMap fun current =>
    (input.states.filter input.permitted.contains).map (current,·)

@[rule "Every requested state offered in the table satisfies the enclosing guard"]
def allowedRow (input : Alternatives) (pair : String × String) : Prop :=
  pair.2 ∈ input.permitted

@[evidence "Enumerating the filtered constructor pairs excludes every disallowed request"]
theorem guarded (input : Alternatives) (rows : List (String × String)) (ok : combinations input rows)
    (pair : String × String) (shown : pair ∈ rows) : allowedRow input pair := by
  unfold combinations at ok
  rw [ok] at shown
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.contains_iff_mem] at shown
  obtain ⟨_, _, _, ⟨_, allowed⟩, rfl⟩ := shown
  exact allowed

private def readings (catalog : String) : Json := Id.run do
  let .ok entries := (Json.parse catalog).bind Json.getArr? | return .null
  return Json.mkObj (entries.toList.filterMap fun e =>
    if (e.getObjVal? "reading").isOk then
      some ((e.getObjValAs? String "id").toOption.get!,e.getObjValD "reading")
    else none)

#guard Id.run do
  let data := readings Warehouse.rulebook.catalog
  let .ok [first, other] := data.getObjValAs? (List Json) "Warehouse.Access.statusOnly" | return false
  let meaning := first.getObjValD "meaning"
  let .ok responses := meaning.getObjValAs? (List String) "responses" | return false
  let .ok rows := meaning.getObjValAs? (List Json) "responseTable" | return false
  let answers := rows.map fun row => row.getObjValD "response"
  return meaning.getObjValD "declaration" == .str "Warehouse.Access.Request.accepted" &&
    answers.head? == some (.str "“Missing”") && answers.contains (.str "“Occupied”") &&
    answers.contains (.str "“Sealed”") && answers.contains (.str "“Opened”") &&
    other.getObjValD "meaning" == .null &&
    (rules_for% [acceptance]).permits [some "“Sealed”", some "“Opened”"] (some responses)

private def accessRows : Option (List (String × String)) := do
  let data := readings Warehouse.rulebook.catalog
  let [clause] ← (data.getObjValAs? (List Json) "Warehouse.Access.access").toOption | none
  guard (clause.getObjValD "when" == .str "If the requested status is not “Removed”")
  let first :: rows ← (clause.getObjValAs? (List Json) "decisions").toOption | none
  guard (first.getObjValD "condition" == .str "No bin has the specified bin number")
  rows.mapM fun row => do
    let text ← (row.getObjValAs? String "condition").toOption
    let ["The current status is ",current," and the requested status is ",target,""] :=
      (text.replace "”" "“").splitOn "“" | none
    return (current,target)

#guard accessRows.any fun pairs =>
  let states : Alternatives := ⟨["Open bin","Sealed","Removed"],["Open bin","Sealed"]⟩
  letI : Decidable (combinations states pairs) := by unfold combinations; infer_instance
  decide (combinations states pairs)

structure RecordChange where
  earlier : List String
  entry : String

@[rule "An append keeps the entire original list in order and adds exactly one record at the end"]
def appended (change : RecordChange) (result : List String) : Prop :=
  result = change.earlier ++ [change.entry]

/-- Read equality with a single record followed by the old list as an insertion at the front. Name every field copied from the request and distinguish the response returned for this request. Check each source against the corresponding field, including inherited inputs. If a field is calculated or comes from an unrecognised source, show Lean for the whole statement. -/
@[rule "A new first entry leaves all previous entries unchanged and in their original order"]
def prepended (change : RecordChange) (result : List String) : Prop :=
  result = change.entry :: change.earlier

structure RepeatRequest where
  comparisons : List Bool
  originalResponse : String
  conflictResponse : String
  before : String

/-- For a decision paired with equality of the before and after views, state that the view stays the same for both outcomes. List only the fields compared with the original record. The original response may itself be a refusal. Do not infer a comparison of the reference from the fact that it identifies the record. -/
@[rule "Keep the view unchanged. If all compared fields match, return the original response. Otherwise report the conflict."]
def repeated (request : RepeatRequest) (responseAndView : String × String) : Prop :=
  responseAndView.2 = request.before ∧
    responseAndView.1 = if request.comparisons.all id then request.originalResponse else request.conflictResponse

run_meta do
  addDocStringCore ``appended ("Only say “exactly one at the end” for equality with the old list followed by a singleton. Check the number against the old length plus one and each copied field against the request. Equality of mapped tuples preserves the key sequence and the named fields, not every field. In a paired change, match old and new records by key. Read new + amount = old as a decrease, new = old + amount as an increase. Keep the otherwise branch. For a conditional update name the changed field, untouched fields and collections, and the result on refusal.\n\nWarehouse: source and generated readings\n\n```lean\n" ++
    (include_str "../Fixtures/Warehouse.lean").trimAscii.toString ++ "\n```\n\n```json\n" ++
    (readings Warehouse.rulebook.catalog).pretty ++ "\n```")

@[rule "A required match means at least one related record. A condition on every match does not imply a unique match."]
def related (condition : Bool) (matchesFound : List Bool) : Prop :=
  (condition = true ↔ matchesFound ≠ []) ∧ ∀ agrees ∈ matchesFound, agrees = true

run_meta do
  addDocStringCore ``related ("Recognise uniqueness from Nodup on a mapped field. Distinguish membership in the same record from a match in another collection. Read a minimum compared with a maximum defaulting to that minimum as a limit only if set. For response ≠ refusal → condition, say that failure of the condition requires refusal. The converse is not required. In a choice list distinguish empty, both present, and one present with the other absent. Each reading contains ordered clauses with when, requirements and decisions. A null reading means show Lean directly.\n\nLibrary: source and generated readings\n\n```lean\n" ++
    (include_str "../Fixtures/Library.lean").trimAscii.toString ++ "\n```\n\n```json\n" ++
    (readings Library.rulebook.catalog).pretty ++ "\n```")

-- Check the actual reading of the run verdict against the checked statement,
-- including combinations where more than one condition is true.
private def rows (catalog : Array Json) : Except String (List (String × String)) := do
  let some item := catalog.find? (·.getObjValD "id" == .str (``Execution.verdict).toString) |
    throw "missing verdict"
  let [clause] ← item.getObjValAs? (List Json) "reading" | throw "expected a verdict table"
  (← clause.getObjValAs? (List Json) "decisions").mapM fun row => do
    return (← row.getObjValAs? String "condition", ← row.getObjValAs? String "response")

def verify (catalog : Array Json) : Except String Unit := do
  for item in catalog do
    let .ok clauses := item.getObjValAs? (List Json) "reading" | continue
    for clause in clauses do
      let sentences ← clause.getObjValAs? (List String) "requirements"
      unless (rules_for% [concise]).permits sentences true do
        throw s!"long generated requirement in {item.getObjValD "id"}"
  let decisions ← rows catalog
  for finding in [Execution.Finding.neverStarted, .interrupted, .disagreement, .agreement] do
    for completed in [0,1] do
      let conditions := [
        ("The finding is “Never started”", finding == .neverStarted),
        ("The finding is “Interrupted”", finding == .interrupted),
        ("The finding is “Disagreement”", finding == .disagreement),
        ("The completed step count is the planned step count", completed == 1),
        ("Otherwise", true)]
      unless decisions.map Prod.fst == conditions.map Prod.fst do throw "unexpected verdict conditions"
      let branches := (decisions.zip conditions).map fun (d,c) => Branch.mk c.2 d.2
      for (status,word) in [(Execution.Status.notRun,"Not run"), (.cutShort,"Cut short"),
          (.failed,"Failed"), (.passed,"Passed"), (.running,"Running")] do
        let output := some s!"“{word}”"
        letI : Decidable (priority branches output) := by unfold priority; infer_instance
        let result : Execution.Result := ⟨1, completed, finding⟩
        letI : Decidable (Execution.verdict result status) := by unfold Execution.verdict; infer_instance
        unless decide (priority branches output) == decide (Execution.verdict result status) do
          throw "the published verdict table changes the expected response"

end English
end ReglurSpec.Publication
