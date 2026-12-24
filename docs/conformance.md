# Checking Reglur against its own requirements

The starting point is [`4461c94`](https://github.com/redoz/reglur/tree/4461c94/rulebook).
Of 317 published requirements, 43 had a linked proof. Sixteen had both
a selected driver check and an illustration. All 16 also had a proof.
Those links describe the book. They cannot tell us what ran.

The first audit adds five requirements about evidence. Of the original 317,
34 have recorded output inspections and 16 have recorded driver evaluations.
These groups do not overlap. The remaining 267 and the five new requirements
have no recorded implementation evidence. The audit checks its own output
but does not credit itself for those checks. The command-line compatibility
suite also runs separately.

## Plan

1. **Establish a repeatable baseline.** Inventory every published rule,
   invariant and transition by declaration. Show illustrations, proofs and
   selected checks separately. Record checks on generated output and checks
   on actual driver replies at the point of evaluation. List the gaps.
2. **Follow a result back to its case.** Start with Reglur’s own book. Link
   the run, scenario, step, check and requirement. Keep model predictions
   separate. Generalise to other books once the same information works for
   generated cases, concurrent steps and partial runs.
3. **Exercise the runner first.** Drive replay, verdicts, law selection and
   concurrency through independent protocol conversations. Include a
   disagreement followed by a malformed reply, a never-selected action and
   histories that agree at one step and diverge later.
4. **Challenge the checks.** Change one behaviour at a time. Require the
   intended requirement to detect it. A crash or timeout cannot stand in for
   the expected counterexample. Record surviving changes for investigation.
5. **Protect the baseline in CI.** Publish evidence for the same revision as
   the book. Compare declaration identities and evidence kinds so a newly
   checked requirement cannot conceal a lost check elsewhere.
6. **Review the gaps by chapter.** Connect existing compilation and
   compatibility checks, add missing cases, and document where inspection or
   proof is appropriate. Move incidental implementation detail out of the
   requirements. Keep externally observable contracts in the book.

## How to read the audit

Open [the audit](https://redoz.github.io/reglur/audit.html) or expand
a requirement in the [book](https://redoz.github.io/reglur/) and follow
**View implementation evidence**. The report includes the audit’s own
requirements, so the inventory grows as the book changes.

An inspection checks an actual artefact produced by Reglur. A driver
evaluation checks a reported observation. A broken requirement still tells
us which case exercised it. An unreadable observation cannot establish an
answer.

Reglur’s own book has a finite set of responses. For each input, Lean checks
whether a rule excludes any response. If every response is permitted, the
step supplies no evidence for that rule. For example, the rule for an incorrect
total has two cases: 2 and 1. Both must produce **Scenario failed**. The total
of 5 tests the rule for a correct total instead. This selection applies to
both model and SUT checks in Reglur’s book. Other books define their own
selection criteria.

The audit only credits checks it records. A gap means that no such result
was captured. A source reference, a successful build or an illustration
alone cannot close it.

The [baseline](../rulebook/Audit.lean) names the requirements protected in
each category. When adding a check, review the result and add the declaration
to the corresponding list. Removing a protected check fails the audit even
if another requirement gains evidence.

## Reproduce the result

From `rulebook/`, run `./run.ps1` for the whole suite, or run just the audit:

```sh
lake build audit subject
lake exe audit .lake/build/site .lake/build/bin/subject
```

On Windows, append `.exe` to `subject`. Open `.lake/build/site/index.html`
or `.lake/build/site/audit.html`. The same directory contains `audit.json`.
The report records the generator revision when available. CI checks the
revision against the checkout and publishes only the successful run.

The self-rulebook currently uses written scripts with one action per step.
Its driver checks use the response. A step link points to the exact input
and model prediction. The result records what the driver returned and
whether the selected law held. Separate replay checks compare the complete
response with the model.
