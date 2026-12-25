import ReglurSpec.Reading

namespace ReglurSpec.Processes

chapter "Building scenarios" where
  description := "Readers can build a scenario from selected actions and events. Each choice shows what the model expects. The available paths do not describe the whole system."

/--
In HTML, put Build a scenario in Scenarios, before the written scenarios.
Offer it even if the book has no written scenarios. Open it on request.
Let the reader choose a starting point by title. Each starting point keeps
its own sequence. A draft never changes the written scenarios or their numbers.
In print, put the selected paths after the written scenarios. Keep both in Scenarios.
Do not present the explored paths as a separate Processes section.
-/
@[rule "Scenarios must offer the scenario builder exactly when the book provides starting points."]
def examplesSection (counts : Nat × Nat) (visible : Bool × Bool) : Prop :=
  visible = (decide (counts.1 + counts.2 > 0), decide (counts.2 > 0))

#guard (rules_for% [examplesSection]).permits (0, 1) (true, true)
#guard (rules_for% [examplesSection]).permits (1, 0) (true, false)
#guard (rules_for% [examplesSection]).permits (0, 0) (false, false)

structure StateInputs where
  selected : List String
  refused : List String

/--
Start with `Process.explore` when the state and the action rules determine what happens next.
Give it a title and a selection of labelled inputs for the current model.
This is `many` applied to `inputs`. Each occurrence takes one selected action or event.
The Lean type `Action` carries both kinds of steps. A fixture cannot be a process choice.
Re-evaluate the selection in the resulting state, even after a refusal.
Do not inspect past requests to determine the choices.

The selection bounds the question, not the system. For example, a booking number may
come from the current calendar. Names and times can have too many possibilities to
list. Omission does not mean prohibition. A request that the system must refuse is
still a possible interaction. A failed law is an error, not a refusal.

Use an explicit flow only to constrain the order or completion of a journey.
Path acceptance concerns that process, not all actions the system can handle.
-/
@[rule "For the current state, exploration must offer every selected request, including requests that the system must refuse."]
def fromState (inputs : StateInputs) (offered : List String) : Prop := offered = inputs.selected

#guard (rules_for% [fromState]).permits ⟨["book", "cancel"], ["cancel"]⟩ ["book", "cancel"]
#guard ! (rules_for% [fromState]).permits ⟨["book", "cancel"], ["cancel"]⟩ ["book"]

structure Position where
  complete : Bool
  actions : List String
deriving DecidableEq

inductive Composition where
  | either (left right : Position)
  | andThen (first second : Position)
  | optional (part : Position)
  | many (part : Position)

/--
Declare a process with a title and a flow. Use ordinary Lean definitions to share flows.
`finish` permits completion with no further actions. `step` takes a label and a typed action.
`request` also takes a function from the expected response to the next flow.
It can use a value such as a booking number from that response.

`either` offers both alternatives in order. `andThen` requires the first flow
before the second. After each action of the first, keep the second as its continuation.
`optional` allows zero or one occurrence. `many` allows any finite number of
occurrences. After an action in a repetition, finish the current occurrence
before repeating. Skipping an empty occurrence must not introduce another choice.
At each position, the typed action and its inputs must identify a unique continuation.
-/
@[rule "Composition must preserve the order of alternatives and distinguish optional actions from required actions."]
def composition (parts : Composition) (result : Position) : Prop :=
  result
    = match parts with
      | .either a b => ⟨a.complete || b.complete, a.actions ++ b.actions⟩
      | .andThen a b =>
        ⟨a.complete && b.complete, a.actions ++ if a.complete then b.actions else []⟩
      | .optional a | .many a => ⟨true, a.actions⟩

/--
Starting with the initial model, `Rulebook.accepts` follows the supplied actions.
At each step select the matching action, run the usual handler and use its expected
response to select the continuation. Carry the resulting model forward.
An unavailable action rejects the path. Reaching a position that requires another
action does not complete the process. Acceptance describes the flow, not a driver run.
-/
@[rule "A process must accept a path exactly when every action matches and the path may end after the last action."]
def acceptance (path : List Bool × Position) (accepted : Bool) : Prop :=
  accepted = (path.1.all id && path.2.complete)

private def compose := rules_for% [composition]
#guard compose.permits (.andThen ⟨false, ["book"]⟩ ⟨true, ["cancel"]⟩) ⟨false, ["book"]⟩
#guard compose.permits (.andThen ⟨true, ["search"]⟩ ⟨false, ["book"]⟩) ⟨false, ["search", "book"]⟩
#guard compose.permits (.many ⟨false, ["search"]⟩) ⟨true, ["search"]⟩
#guard (rules_for% [acceptance]).permits ([true], ⟨false, ["book"]⟩) false

structure Fork where
  remaining : Nat
  choices : List String

/--
Explore each alternative from the same model. Only its own successors inherit
the resulting model. The positive `processDepth` setting limits the steps displayed
on each path. It must not limit acceptance. Show whether each path may end.
Mark a cutoff only when the depth hides further actions.
-/
@[rule "Below the step limit, the process must offer every declared choice in order, independently of the written scenarios."]
def alternatives (fork : Fork) (shown : List String) : Prop :=
  shown = if fork.remaining = 0 then [] else fork.choices

/--
Count each displayed choice once per history, including refusals. Share `processBudget`
across the whole report. Its default is 10000. Reserve all siblings before following any choice.
When they do not fit, reject publication, identify the process and suggest reducing `processDepth`.
Never publish a partial set of choices. The budget does not affect path acceptance.
-/
@[rule "The report must reject a fork if its choices exceed the remaining publication budget."]
def publicationBudget (remainingAndChoices : Nat × Nat) (left : Option Nat) : Prop :=
  left
    = if remainingAndChoices.2 ≤ remainingAndChoices.1 then
        some (remainingAndChoices.1 - remainingAndChoices.2)
      else
        none

#guard (rules_for% [publicationBudget]).permits (30, 30) (some 0)
#guard (rules_for% [publicationBudget]).permits (29, 30) none

structure Selection where
  previous : List String
  keep : Nat
  action : String

/--
Offer the overview of selected paths on request inside the scenario builder.
Opening it must preserve the reader's choices. Show alternatives (`alt`) together.
Use `opt` when the process may end instead of continuing. Preserve shared prefixes.
Mark the depth limit separately from completion.

For `many` of `inputs`, show one `loop` around the alternatives. Reconsider the
inputs after each interaction. Group equal labelled requests and show their distinct
expected responses and notifications. For each outcome, let readers inspect every
preceding sequence that produced it. These sequences describe the explored states,
not universal conditions. Do not infer repetition or concurrency from similar examples.
-/
@[rule "The overview must account for every explored interaction and preserve the preceding sequence for each outcome."]
def overview (explored shown : List (List String × String × String)) : Prop :=
  shown.isPerm explored = true

#guard (rules_for% [overview]).permits [([], "book", "booked"), (["book"], "book", "refused")]
  [(["book"], "book", "refused"), ([], "book", "booked")]
#guard ! (rules_for% [overview]).permits [([], "book", "booked")] [(["book"], "book", "booked")]

/--
In the scenario builder start with an empty sequence. Offer the current alternatives together
inside the sequence diagram. Do not select an action for the reader. Distinguish
possible requests from the selected interactions. After each choice reveal the
expected response, notifications and next choices. Let readers go back or restart.
When a reader changes a choice, remove every later interaction and its evidence.
-/
@[rule "Selecting an alternative must preserve the preceding interactions and replace the rest of the sequence."]
def selection (choice : Selection) (shown : List String) : Prop :=
  shown = choice.previous.take choice.keep ++ [choice.action]

/--
For a book with a vocabulary, let readers generate a Lean scenario draft from
a nonempty path that may end. Use the same action and expected response notation
as `reach`. Preserve the exact requests, including their inputs, and check the last
expected response. Offer Copy Lean scenario without requiring a preview.
Copy the exact draft shown in the preview. If copying fails, open the preview and
select the text for manual copying. A draft is not a written scenario or evidence of execution.
-/
@[rule "The builder must offer a scenario draft only for a nonempty, complete path with a vocabulary."]
def draft (path : List String × Bool × Bool) (available : Bool) : Prop :=
  available = (!path.1.isEmpty && path.2.1 && path.2.2)

#guard (rules_for% [selection]).permits ⟨["book", "wait", "cancel"], 1, "cancel"⟩ ["book", "cancel"]
#guard (rules_for% [draft]).permits (["search"], false, true) false
#guard (rules_for% [draft]).permits (["book"], true, true) true

structure Branch where
  participants : Bool
  fixture : Bool
  checks : List (Option Bool)

/--
Published processes need declared participants and at least one initial choice.
At each position reject duplicate actions, setup and required steps with no choices.
Stop publication on invalid declarations,
unreadable checks or a broken law. Do not silently drop a failing branch.

An action is a possibility. Its expected response and notifications are obligations
conditional on that action. Derive both from the ordinary handler and participant
declaration. Apply the book's selected laws to the step with all observers.
Link applicable checks and their source requirements where available. Do not
add process paths to the scripts sent to a driver.
-/
@[rule "Each published process branch must use a non-setup action with declared participants and satisfy every applicable law."]
def admissible (branch : Branch) (accepted : Bool) : Prop :=
  accepted = (branch.participants && !branch.fixture && ! branch.checks.contains (some false))

structure Path where
  actions : List String
  examples : List (List (List String))

/--
Compare the complete sequence of typed actions from the start, including inputs.
Each action must occupy a step of its own. Never combine steps from different examples.
A later simultaneous group does not invalidate an earlier match. Count written
examples only. Preserve their order and use their whole-book numbers.

In HTML let readers choose alternatives, inspect resulting interactions, highlight
an example's path and see which branches have no illustration. In print retain
the choices, expected outcomes and illustration references. Neither view reports
execution against the system under test.
-/
@[rule "A scenario illustrates a branch only if its opening steps match the entire path to that branch."]
def illustrations (path : Path) (numbers : List Nat) : Prop :=
  numbers
    = path.examples.zipIdx.filterMap fun (steps, i) =>
      if (path.actions.map fun a => [a]).isPrefixOf steps then some (i + 1) else none

private def coverage := rules_for% [illustrations]
private def journey : Path := ⟨
  ["book", "wait", "cancel"],
  [
    [["book"], ["cancel"]], [["book"], ["wait", "cancel"]],
    [["book"], ["wait"], ["cancel"], ["search"]], [["wait"], ["cancel"]]
  ]
⟩

#guard coverage.permits journey [3]
#guard ! coverage.permits journey [1, 2, 3]
#guard coverage.permits { journey with actions := ["book"] } [1, 2, 3]
#guard coverage.permits { journey with examples := [] } []
#guard (rules_for% [alternatives]).permits ⟨1, ["cancel", "wait"]⟩ ["cancel", "wait"]
#guard (rules_for% [alternatives]).permits ⟨0, ["cancel", "wait"]⟩ []
#guard (rules_for% [admissible]).permits ⟨true, false, [none, some true, some false]⟩ false

end ReglurSpec.Processes
