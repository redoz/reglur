# Diagrams as a check on the specification

Design direction, 22 December 2026. For the features available today, see
[Writing a rulebook](writing-a-rulebook.md).

**The rulebook is the product. Diagrams, like tests, are consequences.**

A customer looking at a refused transfer should be able to ask, “Why was
it refused? Could my balance have changed?” A developer starting from
`Account.balance` should be able to find the same decision, the requirement
that governs it and the evidence for it. Neither reader should have to know
which file to open or which example happens to exercise that branch.

If Reglur cannot answer a question, find out why. Never fill the gap by
drawing an arrow by hand.

## Three ways into the same book

- **Domain:** Start with an account, its balance or its status. Follow links
  to the operations that consult or change it and the laws that protect it.
- **Capabilities and events:** Start with a request or an occurrence. See
  its inputs, decisions, possible responses, effects and notifications.
  Follow each outcome to its governing requirements, examples and proofs.
- **Examples:** Follow a written example or build a scenario from selected
  inputs. Open any step to inspect its behaviour, then return to the same
  path. A scenario builder is not a description of a whole business process.

Keep the explanation in domain language. Make the exact checked Lean
available on demand. A link should work in both directions: from a decision
to the rule that governs it, and from that rule to the decisions it governs.

## Choose the picture by the question

| Reader's question | View | Starting point |
| --- | --- | --- |
| What exists and how is it related? | Domain model | Existing entities, identities, relationships and cardinalities |
| What does the domain look like at this moment? | Object diagram | Existing snapshots from example observations |
| Which states are possible? What causes a transition? | State machine | Existing lifecycles, decisions and example links |
| Who can request what? | Use case diagram | Extend existing role and action links into explorable capabilities |
| Why did the system choose this outcome? | Activity diagram | Extend existing decisions with the effects of each branch |
| Who interacts with whom, and in what order? | Sequence diagram | Scenario builder interactions and expected notifications |
| What can happen next? Can we stop here? | Process flowchart | Future view of checked ordering and completion requirements, distinct from selected scenario inputs |
| What triggers a reaction without a request? | Event and reaction diagram | Connect events to guards, effects, notifications and recipients |
| What can affect this field? What can this step change? | Impact diagram | Derive dependencies and effects in both directions |
| Which requirements apply, and what supports them? | Traceability view | Connect behaviour to rules, laws, checks, examples and proofs |

These are views of one specification. Add a view when it answers a reader's
question better than the existing text, table or diagram.

## When a diagram cannot be derived

Consider the claim “A refused transfer preserves both balances.” An example
showing unchanged balances answers *what happened in that example*. It
does not establish the claim for every refusal.

| Finding | What to do |
| --- | --- |
| **Missing knowledge.** The rules allow more than one result and the intended guarantee is absent. | Clarify the intended behaviour. Express it in the executable rulebook, for example as a transition law. |
| **Missing derivation.** Lean already establishes the guarantee, but Reglur cannot follow the helper definition or connect the proof to the outcome. | Improve Reglur's analysis or evidence links. Keep the author's idiomatic Lean. |
| **Undetermined.** Reglur cannot establish whether the guarantee follows. | Say what remains unknown and where the analysis stopped. Do not report a missing requirement as a fact. |
| **Not applicable.** The question assumes something the step does not have, such as a requester for time passing. | Omit that relationship. Its absence is correct. |

Report the gap where the author can act on it. Name the question, the
affected declaration and outcome, the evidence available, and what could
resolve it. For example:

> **Can a refused transfer change `Account.balance`?** The refusal branch
> calls a helper. Reglur could not determine which fields the helper
> preserves. Open the branch and the helper definition.

Keep the checked statement accessible. A partial picture must identify
what it leaves unresolved. A layout limitation calls for a readable table,
not a warning about the specification.

Completeness is relative to the question. Generating every diagram would
not prove that the book contains every business requirement.

## What an arrow may claim

- Derive relationships in Lean from checked declarations and expressions.
  A new declaration should express independently useful domain knowledge
  that can be checked, never instructions to draw a particular picture.
  Wording annotations may improve phrasing, but cannot supply evidence.
- Distinguish **reads**, **may change**, **must change** and **must preserve**.
  Mentioning a field does not establish a change. Rebuilding a record does
  not establish that every field changed. Keep conditions and outcomes
  attached to effects.
- Distinguish permission from success. A customer can request a transfer
  that the system must refuse. A fixture establishes circumstances; it
  never establishes a capability. An event has no requester, but it can
  trigger obligations and notifications.
- Preserve decision priority and the order actually specified. Do not turn
  a simultaneous change of two balances into a sequence of internal calls.
  An expected notification does not establish delivery.
- Keep examples, proofs and SUT results distinct. Never infer a general
  rule from sampled paths. Mark exploration limits. An unshown choice is
  not necessarily prohibited.
- Use the same derived facts and drawings in HTML and print. Offer a
  readable text or table equivalent. Make source links and return paths
  usable without relying on colour, hover or a large screen.

## Build order and review questions

For each increment, first specify the intended behaviour in
[Reglur's executable rulebook](../rulebook/ReglurSpec/), check it, then
implement and verify it. Include a case where the evidence is insufficient.

1. **Explorable use cases and event pages.** From the appointments use
   cases, can a reader open booking and find its possible refusals? Can
   they find time passing separately and see when a reminder is due?
2. **Impact in both directions.** From a transfer, can a reader identify
   the affected accounts? From a balance, can they find the operations
   that may change it and distinguish them from setup?
3. **Decisions, effects and event reactions.** Can a reader follow an
   accepted and a refused transfer to their respective effects? Can they
   explain why an hour passing sometimes produces no reminder?
4. **Process flowcharts.** Which ordering and completion conditions does
   the specification establish independently of the builder's selected
   inputs? Can we show these without generalising from explored paths?
5. **Whole-book traceability.** Can a developer start at a field, response
   or rule, find every established connection in either direction, and
   see which questions remain unresolved?

Carry declaration identities and evidence links from the first increment.
The final step brings those links together across the book.
