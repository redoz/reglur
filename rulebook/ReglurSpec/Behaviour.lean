import ReglurSpec.Rulebooks

namespace ReglurSpec.Behaviour

chapter "Actions, events, rules and laws" where
  description := "An action defines what someone can request. An event describes what can happen without a request. A rule limits the possible responses. The model specifies the expected response, announcements and changes. A law states what must hold whenever it applies."

structure Decision where
  alternatives : List String
  permittedByEachRule : List (List String)

/--
The author supplies the alternatives. Repeating a response does not create another possibility.
-/
@[rule "A response is available exactly when the author offers it and every selected rule permits it."]
def permitted (decision : Decision) (available : List String) : Prop :=
  available.Nodup ∧ (∀ answer ∈ available, answer ∈ decision.alternatives)
    ∧ ∀ answer ∈ decision.alternatives,
      (answer ∈ available ↔ ∀ allowed ∈ decision.permittedByEachRule, answer ∈ allowed)

@[evidence "If the alternatives are distinct and no rules apply, every offered alternative remains available."]
theorem unrestricted (alternatives : List String) (distinct : alternatives.Nodup)
    : permitted ⟨alternatives, []⟩ alternatives := by
  simp [permitted, distinct]

structure Observation where
  before : String
  after : String
deriving DecidableEq

structure Law where
  kind : Authoring.Kind
  allowsState : String → Prop
  allowsChange : String → String → Prop

@[rule "An invariant must hold after the step regardless of the previous state."]
def invariantHolds (law : Law) (observation : Observation) : Prop :=
  law.kind = .invariant → law.allowsState observation.after

@[rule "The change from one observation to the next must satisfy the transition law."]
def transitionHolds (law : Law) (observation : Observation) : Prop :=
  law.kind = .transition → law.allowsChange observation.before observation.after

structure Step where
  purpose : Authoring.Purpose
  before : String
  after : String
  applicableLaws : List String

@[rule "After an action or event, Reglur must check every applicable law. After setup, Reglur must skip those checks."]
def checks (step : Step) (checked : List String) : Prop :=
  checked = if step.purpose = .fixture then [] else step.applicableLaws

#guard (rules_for% [checks]).permits ⟨.event, "before", "after", ["Send reminders"]⟩
  ["Send reminders"]
#guard (rules_for% [checks]).permits ⟨.fixture, "before", "after", ["Send reminders"]⟩ []

@[transition "Each step must start in the state that the preceding step left, even after setup."]
def continuity (previous next : Step) : Prop := previous.after = next.before

end ReglurSpec.Behaviour

namespace ReglurSpec.Exploration

chapter "Exploring behaviour" where
  description := "A written scenario illustrates a requirement. Exploration looks for behaviour that the examples miss. The model can reveal a possible response. The driver can report which parts of the system under test the search reached."

structure Search where
  previouslyReached : List String
  reachedNow : List String

@[rule "A search must report each location exactly once, on the first visit."]
def discoveries (search : Search) (new : List String) : Prop :=
  new.Nodup ∧ (∀ place ∈ new, place ∈ search.reachedNow ∧ place ∉ search.previouslyReached)
    ∧ ∀ place ∈ search.reachedNow, place ∉ search.previouslyReached → place ∈ new

@[transition "Further exploration must preserve all earlier discoveries."]
def cumulative (before after : List String) : Prop := ∀ place ∈ before, place ∈ after

@[evidence "Adding discoveries preserves every result of the earlier search."]
theorem extend (earlier discoveries : List String)
    : cumulative earlier (earlier ++ discoveries) := by
  intro place found
  exact List.mem_append_left _ found

end ReglurSpec.Exploration
