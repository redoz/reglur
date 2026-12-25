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

## Audit another rulebook

The compiled book provides the same audit command. For example, from
`rulebook/`, build `conformance` and `compatibility` to try the controls:

```sh
lake build conformance compatibility
lake exe conformance audit --plan --seed 1 --law Admission.unwind
lake exe conformance audit .lake/build/example --seed 1 .lake/build/bin/compatibility --control wrong
```

The second command resolves the selection without a driver. The last
command deliberately fails. Open `audit.html` in `.lake/build/example`,
find the reverse-order requirement, and follow the link to step 4. Both
responses are `true`. The callbacks ran in the order 2, 3, 1. The model
predicted 3, 2, 1. The next check at that step was never evaluated.

Use `--scenario Admission.race` for a written case, or `--tag race` for a
tagged set. Add `--mode compare` or `--mode laws` to run a single pass.
Exit status 1 means a disagreement, 2 means incomplete work, and 0 means
the selection passed. A later interruption preserves an earlier disagreement.

### Select the same cases across commands

`run`, `laws`, `audit`, and `reach` share the case selectors. For example:

```sh
lake exe conformance run --exclude-tag race .lake/build/bin/compatibility --control first
lake exe conformance laws --seed 1 --law Admission.unwind
lake exe conformance laws --seed 1 --law Admission.unwind .lake/build/bin/compatibility --control wrong
lake exe conformance reach --exclude-tag race --tries 0 --with .lake/build/bin/compatibility --control probes
```

Choose declarations with `--scenario` or generated cases with `--seed`.
Repeat either selector for alternatives within that kind. Seeds start at zero.
`--tag` requires at least one requested tag. `--exclude-tag` vetoes a match.
Generated cases have no tags. Cases keep their book order and original numbers.
Unknown names, out-of-range seeds, and empty selections stop execution before
the driver starts. `--law` selects an exact declaration or binding key for
model and driver law checks. The legacy `--only` filter narrows the selected
scenario titles for `run` and law titles for `laws` with a driver.

For `reach`, selection controls the starting examples. Search can still
discover new paths. Model search starts with written cases unless you select
seeds. Driver search includes random cases by default. `--everything` omits
written cases and cannot be combined with selectors.

### Require evidence

Use `audit --require-driver NAME` to require a readable check on a driver
reply for one requirement. `--require-evidence NAME` also accepts an output
inspection. Use the full Lean declaration name, repeat the flag to require
several declarations, or quote `'*'` for the whole inventory. These checks
include requirements with no law binding. Missing evidence gives status 2
unless a failure takes precedence.

### Attach results from other suites

Pass `--external FILE` to `audit`, or set `Audit.Options.external` in Lean.
The file contains clauses and test results. A clause targets a chapter or
requirement by declaration name. For example:

```json
{
  "clauses": [{
    "target": "Admission.oneWinner",
    "title": "Competing claims",
    "statement": "Only the successful claimant receives a ticket.",
    "suite": "UI",
    "groups": ["claims"]
  }],
  "results": [{
    "suite": "UI",
    "group": "claims",
    "name": "Two windows claim the last ticket",
    "source": "https://example.org/tests/claims.cs#L23",
    "outcome": "passed"
  }]
}
```

Every cited suite and group must have results. Every result needs a
clause. Within a group, use an optional string `id` for tests that share
a display name. Otherwise the name identifies the test. All fields are
public, even when driver data is redacted. Supply HTTPS links to the
tested revision. The audit records the supplied results without running
the suite or fetching its sources.

The JSON report keeps `external` and `externalStatus` separate from
`driverStatus`. A `failed` test gives status 1. A `skipped` test gives
status 2 when no tests failed. Across both sources a failure takes
precedence. External tests leave driver coverage and inspections unchanged.

### Run a finite table of scenarios

Use a `Reglur.Family` for cases worth running individually without listing
every row in the reader. Each row pairs public parameter values with an
ordinary scenario. For example, the [conformance book](../rulebook/Conformance.lean)
varies how many requests precede the competition:

```lean
def competitions : Reglur.Family (Scenario Unit) where
  name := `Admission.competitions
  rows := [0, 2, 4].map fun count =>
    ([("count", toString count)], do
      for i in [:count] do register (i + 1)
      race)
```

Set `families := [competitions]` in `declare_rulebook`. Select a family
explicitly. A normal run still uses the written and random scenarios.

```sh
lake exe conformance audit --plan --family Admission.competitions --param count=2
lake exe conformance run --family Admission.competitions .lake/build/bin/compatibility --control first
```

Rows share a nonempty list of distinct column names in the same order.
The complete set of values must identify exactly one row within the family.
Repeat `--param` for alternatives in one column or to constrain several
columns at once. `--family` can also be repeated. Tags on the family apply
to every row. Positions follow the written cases and random seeds.
Family names and parameters are public in plans and reports, including
redacted audits. Keep private inputs inside the scenario.

### Search for behaviour

By default, `reach` looks for the shapes described in the vocabulary. A
nonempty `goals` list replaces those targets. For example:

```lean
  goals := [
    .response "Acquisition refused" Action.input.acquire (fun _ granted => !granted),
    ⟨"Run registered callbacks", fun before action out =>
      (Action.input.schedule action).isSome && !before.registered.isEmpty &&
      out.model.history.callbacks == before.registered⟩
  ]
```

The first goal inspects the response to one kind of request. The second
uses the model before and after the step. Give each goal a distinct title.
The model search and driver suggestions use the same targets. Driver probe
hits still measure which parts of the implementation ran.

### Require checks on simultaneous requests

`--require-group` requires a readable group check on each simultaneous
step. `--require-specific` applies to individual business steps. Both
options require a law pass. An invariant alone satisfies neither option.
For example:

```sh
lake exe conformance audit .lake/race --tag race --mode laws --require-group --law Admission.oneWinner .lake/build/bin/compatibility --control first
```

In `audit.json`, `groupChecks` lists the checks with readable results for
that group. A broken check counts as evaluated and fails the audit.

### Replay against an identified build

The audit prints private replay paths for failures. Use the path for the
law run in place of `FILE`:

```sh
lake exe conformance replay FILE --repeat 2 .lake/build/bin/compatibility --control wrong
```

Replay uses the saved requests, including simultaneous groups and observer
settings. It renews names and learns handles from the new session. It cannot
force the original schedule or repeat assertions from the Lean scenario.
If the build changed, `--against-current` permits a regression check with
the same vocabulary.

For a recorded disagreement, add `--reduce` to print a shorter Lean scenario
when possible. After every requested replay reproduces the failure, Reglur
tries deleting one complete step at a time before the failing step. Each
trial starts afresh and must fail at the retained final step on the same
law or the same comparison channel and observer. Simultaneous groups and
observer settings stay intact. The original recording stays unchanged.
The result can depend on scheduling and need not be the shortest possible
scenario.

For a driver launched by a host such as `dotnet`, the host executable can
stay unchanged while the application changes. Supply the SUT revision and
a digest computed by your build over the driver and its dependencies:

```sh
lake exe conformance audit .lake/build/example --seed 1 \
  --implementation-revision "$SUT_REVISION" --dependency-digest "$DRIVER_DIGEST" \
  .lake/build/bin/compatibility --control wrong
lake exe conformance replay FILE \
  --implementation-revision "$SUT_REVISION" --dependency-digest "$DRIVER_DIGEST" \
  .lake/build/bin/compatibility --control wrong
```

Both values are optional and public. Reglur records them as supplied; it
does not discover dependencies or verify the caller's digest. Recompute the
values from the build you intend to run. The audit displays them and stores
them under `edition.implementation` in `audit.json`. The top-level `revision`
identifies Reglur. Adding, dropping, or changing either value requires
`--against-current`. Recordings without either value retain their original format.

Keep `.reglur/runs/` private. `--redact FIELD` removes a named field from
exported observations and suppresses driver diagnostics. Review the book's
own source and examples separately before sharing an edition.

## Large audits

The audit saves each attempt before starting the next one. It keeps the
book, plan, run index, coverage counts, and current attempt in memory.
Allow disk space for temporary rows under `.reglur/runs/` and for the new
edition alongside the previous one until publication succeeds.

The HTML shows up to 32 passing evaluations per entry. Above that limit it
shows the first three passes. It always includes violations, interruptions,
and the observations behind every displayed check. `audit.json` includes
all attempts and evaluations, even when the HTML shows a sample.

For a custom Lean audit, `Options.observe` receives the original case
position and each observation as the attempt finishes. `Options.verify`
receives a summary and the directory containing the staged files. It can
check the files before publication. Keep any observations needed by the
verifier in the calling book. Reglur’s self-audit uses this hook to compare
its small, fixed set of driver replies with the exported results.
