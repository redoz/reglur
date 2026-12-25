import ReglurSpec.Execution

namespace ReglurSpec.Validation.Lifecycles

chapter "Lifecycles" where
  description := "Attach @[lifecycle Entity.field] to a Reglur.Lifecycle for the field's enumeration. The field must belong to a declared entity. Each state is a constructor without arguments. At build time, Reglur must be able to determine the initial state, terminal states and transitions."

open Reglur

structure Graph where
  State : Type
  lifecycle : Lifecycle State

structure History extends Graph where
  states : List State

/--
If a set contains the initial state and is closed under transitions, it must contain every state.
A lifecycle can have cycles or no terminal states.
-/
@[invariant "Every state must be reachable from the initial state in zero or more transitions."]
def reachable (graph : Graph) : Prop :=
  let life := graph.lifecycle
  ∀ contains : graph.State → Prop,
    contains life.initial → (∀ edge ∈ life.transitions, contains edge.1 → contains edge.2)
      → ∀ state, contains state

@[invariant "A terminal state must have no outgoing transitions. Every other state must have at least one."]
def terminals (graph : Graph) : Prop :=
  let life := graph.lifecycle
  ∀ state, state ∈ life.terminal ↔ ¬ ∃ next, (state, next) ∈ life.transitions

/--
Lifecycle.Allows before after requires a declared transition for that ordered pair, even if both states are equal. Lifecycle.ValidHistory checks observations. Repeating an observation does not require an explicit loop, even at a terminal state. A history need not reach a terminal state. With DecidableEq on states, Lean can decide both propositions.
-/
@[invariant "A history must start with the initial state. Every change must follow a declared transition."]
def history (trace : History) : Prop :=
  let life := trace.lifecycle
  let observations := trace.states
  observations.head? = some life.initial
    ∧ ∀ pair ∈ observations.zip observations.tail, pair.1 ≠ pair.2 → pair ∈ life.transitions

theorem valid (life : Lifecycle α) (observations : List α)
    : history ⟨⟨α, life⟩, observations⟩ ↔ life.ValidHistory observations := by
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

@[evidence "Every history that the checker accepts follows the declared lifecycle."]
theorem sound (life : Lifecycle α) (observations : List α) (ok : life.ValidHistory observations)
    : history ⟨⟨α, life⟩, observations⟩ :=
  (valid life observations).mpr ok

open ReglurSpec.Execution

@[evidence "Every declared run status is reachable."]
theorem runStates : reachable ⟨Status, progress⟩ := by
  intro contains waiting step
  have running : contains Status.running := step (.waiting, .running) (by decide) waiting
  intro state
  cases state with
  | waiting => exact waiting
  | running => exact running
  | notRun => exact step (.waiting, .notRun) (by decide) waiting
  | passed => exact step (.running, .passed) (by decide) running
  | failed => exact step (.running, .failed) (by decide) running
  | cutShort => exact step (.running, .cutShort) (by decide) running

@[evidence "Exactly the four terminal run statuses have no outgoing transitions."]
theorem runEnds : terminals ⟨Status, progress⟩ := by
  intro state
  cases state <;> simp [progress]

end ReglurSpec.Validation.Lifecycles
