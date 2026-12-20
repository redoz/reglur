import ReglurSpec.Validation
import Fixtures.Garden

namespace ReglurSpec.Publication

structure Prediction where
  setup : Bool
  concurrent : Bool
  earlierGroup : Bool
  thorough : Bool
  observers : List (String × Bool)

structure ExampleStep where
  hasResponse : Bool
  views : List String

/-- Every example starts at the initial model. Show the written steps and mark setup. Preserve structured inputs omitted from the title, with their original JSON. Display observations before and after each ordinary action. A prediction is not a successful run. -/
@[rule "After the first concurrent group, do not publish one order as the prediction. Omit setup views and skip slow views on quick steps."]
def predictions (step : Prediction) (shown : ExampleStep) : Prop :=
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

namespace English
chapter "Reading checked statements" where
  description := "Publish the author's title and the checked Lean statement together. Derive a reading from the entire elaborated expression when its meaning can be preserved. English helps a reviewer read the requirement. Lean decides what it means."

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

-- Check the actual reading of the run verdict against the checked statement,
-- including combinations where more than one condition is true.
private def rows (catalog : Array Json) : Except String (List (String × String)) := do
  let some item := catalog.find? (·.getObjValD "id" == .str (``Execution.verdict).toString) |
    throw "missing verdict"
  let [clause] ← item.getObjValAs? (List Json) "reading" | throw "expected a verdict table"
  (← clause.getObjValAs? (List Json) "decisions").mapM fun row => do
    return (← row.getObjValAs? String "condition", ← row.getObjValAs? String "response")

def verify (catalog : Array Json) : Except String Unit := do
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
          throw "the published verdict table changes the required response"

end English
end ReglurSpec.Publication
