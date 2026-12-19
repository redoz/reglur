# Stating a law once

How many tests may run at once? In the [admission rulebook](../examples/raun-admission/Admission/Laws.lean),
the answer is a property of the run as we can see it:

```lean
@[invariant "no more candidates run at once than the limit"]
def withinLimit (run : Loop) : Prop :=
  run.running.length ≤ run.limit
```

An **invariant** needs one observation. A **transition** needs two. For
example, a stop request may arrive during a step, but it cannot disappear:

```lean
@[transition "a request to cancel or stop is never taken back"]
def requestsPersist (before after : Loop) : Prop :=
  (before.cancelRequested → after.cancelRequested) ∧
  (before.stopRequested → after.stopRequested)
```

Both definitions are ordinary Lean propositions. The annotation records
what kind of law it is and how to name it in a report.

## What did we prove?

The admission book defines `InEveryRun` to mean after **any** sequence of
actions, starting from the fresh model. The observer `loop` shows the run.
This proof uses the very same `withinLimit`:

```lean
theorem within_limit :
    InEveryRun fun run => withinLimit (loop.sees run) :=
  fun steps => (always_sound steps).room
```

This proves a fact about the rules. Writing `@[invariant]` alone proves
nothing. A law can be useful in a proof even if we cannot run it.

## What did we observe?

Select the laws explicitly in the book:

```lean
laws := laws_for% loop [withinLimit, requestsPersist]
```

This produces a `List Reglur.Law`. Combine it with other lists using `++`.
Each selected predicate must be decidable, and its view type must match the
observer and support `Lean.FromJson`. Reglur reports a missing or unreadable
observation as an error. Choose an observer available at every step.

Run `laws` to check the scenarios against the rules, or `laws DRIVER` to
check what the system under test actually showed. Invariants check the view
after each step. Transitions compare the views before and after the step.
For the first comparison the runner uses the fresh model's view as the
starting point. A `together` step gives one comparison for the whole group.
These checks cannot establish what happened between observations.

For a promise that also needs the action, return value or announcements,
use a `Reglur.Law` over `Reglur.Seen` directly. For example, “a stop
request is remembered **when made**” needs the action. “A stop request
never disappears” only needs the two views.
