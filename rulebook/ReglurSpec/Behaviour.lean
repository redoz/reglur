import ReglurSpec.Rulebooks

namespace ReglurSpec.Behaviour

chapter "Actions, rules and laws" where
  description := "An action says what someone can ask for. A rule constrains an answer. The model predicts what the action returns, what it announces and what changes. A law states what must hold whenever it applies."

structure Decision where
  alternatives : List String
  permittedByEachRule : List (List String)

/-- The author supplies the alternatives. Repeating an answer does not create another possibility. -/
@[rule "An answer is available exactly when it was offered and every selected rule permits it"]
def permitted (decision : Decision) (available : List String) : Prop :=
  available.Nodup ∧ (∀ answer ∈ available, answer ∈ decision.alternatives) ∧
    ∀ answer ∈ decision.alternatives,
      (answer ∈ available ↔ ∀ allowed ∈ decision.permittedByEachRule, answer ∈ allowed)

@[evidence "With no requirements, every offered alternative remains available"]
theorem unrestricted (alternatives : List String) (distinct : alternatives.Nodup) :
    permitted ⟨alternatives, []⟩ alternatives := by
  simp [permitted, distinct]

structure Observation where
  before : String
  after : String
deriving DecidableEq

structure Law where
  kind : Authoring.Kind
  allowsState : String → Prop
  allowsChange : String → String → Prop

@[rule "An invariant concerns the state after the step, regardless of the previous state"]
def invariantHolds (law : Law) (observation : Observation) : Prop :=
  law.kind = .invariant → law.allowsState observation.after

@[rule "A transition law concerns the change from the previous observation to the next"]
def transitionHolds (law : Law) (observation : Observation) : Prop :=
  law.kind = .transition → law.allowsChange observation.before observation.after

structure Step where
  purpose : Authoring.Purpose
  before : String
  after : String
  applicableLaws : List String

@[rule "Check every applicable law after an action. Do not apply those checks to setup."]
def checks (step : Step) (checked : List String) : Prop :=
  checked = if step.purpose = .fixture then [] else step.applicableLaws

@[transition "The next step begins where the preceding step ended, including after setup"]
def continuity (previous next : Step) : Prop :=
  previous.after = next.before

end ReglurSpec.Behaviour

namespace ReglurSpec.Exploration

chapter "Exploring behaviour" where
  description := "A written scenario illustrates a promise. Exploration looks for behaviour the examples have missed. The model can reveal a possible response. A driver can report which parts of the system were actually reached."

structure Search where
  previouslyReached : List String
  reachedNow : List String

@[rule "Report a discovery only the first time a search reaches it"]
def discoveries (search : Search) (new : List String) : Prop :=
  new.Nodup ∧ (∀ place ∈ new, place ∈ search.reachedNow ∧ place ∉ search.previouslyReached) ∧
    ∀ place ∈ search.reachedNow, place ∉ search.previouslyReached → place ∈ new

@[transition "Exploring more scenarios cannot erase an earlier discovery"]
def cumulative (before after : List String) : Prop :=
  ∀ place ∈ before, place ∈ after

@[evidence "Adding discoveries preserves every result of the earlier search"]
theorem extend (earlier discoveries : List String) : cumulative earlier (earlier ++ discoveries) := by
  intro place found
  exact List.mem_append_left _ found

end ReglurSpec.Exploration
