import ReglurSpec.Reading

namespace ReglurSpec.Processes

chapter "Business processes" where
  description := "A process shows what could happen. A written example can illustrate one path. A process need not describe every possible input."

structure Fork where
  remaining : Nat
  choices : List String

/-- Declare a process with a title, a positive step limit and a function named choices.
The function receives the current model and the actions so far, oldest first.
It returns a list of pairs. Each pair names a choice and supplies a typed action.
Start at the initial model with an empty history. Each choice starts from the same
model as its siblings. Only its own successors inherit the resulting model.

The reader may stop at any point. The same action may recur at later steps.
An empty list ends this path. At the limit, mark the boundary instead of claiming
the business process has ended. The limit bounds each path, not the number of paths. -/
@[rule "Below the step limit, the process must offer every declared choice in order, independently of the written examples."]
def alternatives (fork : Fork) (shown : List String) : Prop :=
  shown = if fork.remaining = 0 then [] else fork.choices

structure Branch where
  participants : Bool
  fixture : Bool
  checks : List (Option Bool)

/-- Processes need declared participants and at least one initial choice.
At each fork reject duplicate actions. Stop publication on invalid declarations,
unreadable checks or a broken law. Do not silently drop a failing branch.

An action is a possibility. Its expected response and notifications are obligations
conditional on that action. Derive both from the ordinary handler and participant
declaration. Apply the book's selected laws to the step with all observers.
Link applicable checks and their source requirements where available. Do not
add process paths to the scripts sent to a driver. -/
@[rule "Each process branch must use a business action with declared participants and satisfy every applicable law."]
def admissible (branch : Branch) (accepted : Bool) : Prop :=
  accepted = (branch.participants && !branch.fixture && !branch.checks.contains (some false))

structure Path where
  actions : List String
  examples : List (List (List String))

/-- Compare the complete sequence of typed actions from the start, including inputs.
Each action must occupy a step of its own. Never combine steps from different examples.
A later simultaneous group does not invalidate an earlier match. Count written
examples only. Preserve their order and use their whole-book numbers.

In HTML let readers choose alternatives, inspect resulting interactions, highlight
an example's path and see which branches have no illustration. In print retain
the choices, expected outcomes and illustration references. Neither view reports
execution against the system under test. -/
@[rule "An example illustrates a branch only if its opening steps match the entire path to that branch."]
def illustrations (path : Path) (numbers : List Nat) : Prop :=
  numbers = path.examples.zipIdx.filterMap fun (steps, i) =>
    if (path.actions.map fun a => [a]).isPrefixOf steps then some (i + 1) else none

private def coverage := rules_for% [illustrations]
private def journey : Path :=
  ⟨["book", "wait", "cancel"],
   [[["book"], ["cancel"]], [["book"], ["wait", "cancel"]],
    [["book"], ["wait"], ["cancel"], ["search"]], [["wait"], ["cancel"]]]⟩

#guard coverage.permits journey [3]
#guard !coverage.permits journey [1, 2, 3]
#guard coverage.permits { journey with actions := ["book"] } [1, 2, 3]
#guard coverage.permits { journey with examples := [] } []
#guard (rules_for% [alternatives]).permits ⟨1, ["cancel", "wait"]⟩ ["cancel", "wait"]
#guard (rules_for% [alternatives]).permits ⟨0, ["cancel", "wait"]⟩ []
#guard (rules_for% [admissible]).permits ⟨true, false, [none, some true, some false]⟩ false

end ReglurSpec.Processes
