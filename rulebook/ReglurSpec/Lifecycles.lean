import ReglurSpec.Execution

namespace ReglurSpec.Validation.Lifecycles

chapter "Lifecycles" where
  description := "Attach @[lifecycle Entity.field] to a Reglur.Lifecycle of the field's enumeration. The field must belong to a declared entity. Each state is a constructor without arguments. The initial state, terminal states and transitions must be known at build time."

open Reglur

structure Graph where
  State : Type
  lifecycle : Lifecycle State

structure History extends Graph where
  states : List State

/-- Every closed set containing the initial state contains every state.
This also permits cycles and lifecycles with no final state. -/
@[invariant "Every state must be reachable from the initial state by following zero or more transitions"]
def reachable (graph : Graph) : Prop :=
  let life := graph.lifecycle
  ∀ contains : graph.State → Prop, contains life.initial →
    (∀ edge ∈ life.transitions, contains edge.1 → contains edge.2) →
    ∀ state, contains state

@[invariant "A terminal state has no outgoing transition. Every other state has at least one."]
def terminals (graph : Graph) : Prop :=
  let life := graph.lifecycle
  ∀ state, state ∈ life.terminal ↔ ¬ ∃ next, (state, next) ∈ life.transitions

/-- Lifecycle.Allows before after means the ordered pair is a declared transition, even when both states are equal. Lifecycle.ValidHistory checks observations. Repeating an observation does not require an explicit loop, even at a terminal state. A history need not reach a terminal state. Both propositions are decidable given DecidableEq on states. -/
@[invariant "A history starts with the initial state. Every change must be a declared transition."]
def history (trace : History) : Prop :=
  let life := trace.lifecycle
  let observations := trace.states
  observations.head? = some life.initial ∧
    ∀ pair ∈ observations.zip observations.tail, pair.1 ≠ pair.2 → pair ∈ life.transitions

theorem valid (life : Lifecycle α) (observations : List α) :
    history ⟨⟨α, life⟩, observations⟩ ↔ life.ValidHistory observations := by
  classical
  simp [history, Lifecycle.ValidHistory, Lifecycle.Allows]
  intro _
  constructor
  · intro step a b adjacent
    by_cases same : a = b
    · exact .inl same
    · exact .inr (step a b adjacent same)
  · intro step a b adjacent different
    exact (step a b adjacent).resolve_left different

@[evidence "Every history accepted by the checker follows the declared lifecycle"]
theorem sound (life : Lifecycle α) (observations : List α) (ok : life.ValidHistory observations) :
    history ⟨⟨α, life⟩, observations⟩ := (valid life observations).mpr ok

open ReglurSpec.Execution

@[evidence "Every declared run status is reachable"]
theorem runStates : reachable ⟨Status, progress⟩ := by
  intro contains waiting step
  have running : contains Status.running := step (.waiting,.running) (by decide) waiting
  intro state
  cases state with
  | waiting => exact waiting
  | running => exact running
  | notRun => exact step (.waiting,.notRun) (by decide) waiting
  | passed => exact step (.running,.passed) (by decide) running
  | failed => exact step (.running,.failed) (by decide) running
  | cutShort => exact step (.running,.cutShort) (by decide) running

@[evidence "The four final run statuses are precisely the ones with no next status"]
theorem runEnds : terminals ⟨Status, progress⟩ := by
  intro state
  cases state <;> simp [progress]

end ReglurSpec.Validation.Lifecycles
