import ReglurSpec.Validation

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
