# Reglur's own rulebook

The [HTML](https://redoz.github.io/reglur/) and [PDF](https://redoz.github.io/reglur/index.pdf)
editions publish the requirements under `ReglurSpec`. A declaration states
intended behaviour. Lean can check that it is well formed without establishing
that Reglur implements it. Follow the links to see which requirements have a
proof, a selected check or an example. The [compatibility checks](Compatibility.lean)
also exercise the command line and protocol against separate executables.

The [conformance audit](https://redoz.github.io/reglur/audit.html) lists every
requirement in reading order. Choose a chapter in the contents to focus on
its rules and laws. Use **SUT checks** to see the cases run
against the system under test, or **Gaps** to see where the audit recorded
neither a readable driver result nor an output inspection. Expand **SUT checks**
to compare actual replies with predictions. **Model checks** test the predictions
alone. Each result links to the step in the book.
[Download the observations as JSON](https://redoz.github.io/reglur/audit.json).

## Where to start

Start with [A complete example](https://redoz.github.io/reglur/#chapter-ReglurSpec.Authoring.Worked).
The [online course rulebook](https://redoz.github.io/reglur/courses.html)
([source](Courses.lean)) follows a team ordering seats,
submitting the order, receiving payment confirmation and inviting learners.
Open [Enrol in a course](https://redoz.github.io/reglur/courses.html#U03)
to see when a learner can enrol and what happens on refusal. Follow its
scenarios to see two learners try to claim the last seat. The [written scenarios](Courses/Scenarios.lean)
also show repeat invitations and concurrent changes to the reminder delay.

Try [claiming the same seat again](https://redoz.github.io/reglur/courses.html#S11).
The invitation is used and the seat is taken. Follow **Model decisions**
from the claim action to see which reason the learner hears, which
requirements determine it, and what Lean proved. The
[authoring guide](../docs/deriving-handlers.md) walks through the code.

The [exchange](Exchange.lean) selects “Add twice” and one law from that book.
In the second response try changing
both totals from 5 to 4. The model comparison must fail but the law must pass:
the total still increased from 2.

For a larger example, follow a [bank transfer](../examples/banking/Banking/Scenarios.lean)
from its [rules](../examples/banking/Banking/Rules.lean) to its
[proofs](../examples/banking/Banking/Proofs.lean). The [vending machine](../examples/vending/Vending.lean)
shows how [C#](../examples/vending/csharp/Vending.Driver) and
[Rust](../examples/vending/rust/driver) drivers use the same vocabulary.

| Topic | Where to read |
|---|---|
| Declarations and names | [Writing a rulebook](https://redoz.github.io/reglur/#chapter-ReglurSpec.Authoring), [composition](https://redoz.github.io/reglur/#chapter-ReglurSpec.Composition) |
| Identity, bounds, histories and derived checks | [Domain validation](https://redoz.github.io/reglur/#chapter-ReglurSpec.Validation) |
| Requirements, resolution, recording and replay | [Behaviour](https://redoz.github.io/reglur/#chapter-ReglurSpec.Behaviour), [decisions](https://redoz.github.io/reglur/#chapter-ReglurSpec.Decisions), [recording](https://redoz.github.io/reglur/#chapter-ReglurSpec.Recording), [execution](https://redoz.github.io/reglur/#chapter-ReglurSpec.Execution) |
| Driver integration | [Protocol 2](https://redoz.github.io/reglur/#chapter-ReglurSpec.Protocol), [vocabulary 1](https://redoz.github.io/reglur/#chapter-ReglurSpec.Protocol.Vocabulary) |
| Repeatable generation and coverage | [Exploration](https://redoz.github.io/reglur/#chapter-ReglurSpec.Exploration) |
| Reader, checks and proofs | [Publication](https://redoz.github.io/reglur/#chapter-ReglurSpec.Publication), [evidence](https://redoz.github.io/reglur/#chapter-ReglurSpec.Evidence) |
| CLI options, selection and exit status | [Using a rulebook](https://redoz.github.io/reglur/#chapter-ReglurSpec.Commands) |

## Checking Reglur against the book

`./run.ps1` builds the [audit](Audit.lean) and the linked edition under
`.lake/build/site/`. It also runs the audit against a faulty resolver and
checks the resulting counterexample. See the [conformance plan](../docs/conformance.md).

From `rulebook/`, read the example and check the exchange and Reglur:

```sh
lake build courses compatibility exchange spec subject
lake exe courses report .lake/build/courses.html
lake exe courses laws
lake exe compatibility --exchange .lake/build/bin/exchange
lake exe compatibility .lake/build/bin/spec .lake/build/bin/subject
```

The [checker](Compatibility.lean) starts a separate process. For the course order it
acts as a driver, returning totals of 5, 4 and 1. It also distinguishes
silence from unknown announcements. For the full book it compares
listing, chapter membership and vocabulary with the reference declarations,
checks stale input and invalid options, checks model and driver laws,
selects two scripts for parallel execution and supplies a faulty resolver
to both `run` and `laws`. It checks that a malformed reply or failed shutdown
preserves earlier failures. Extra arguments are vocabulary
files to validate. Passing these checks establishes interoperability for
these cases, not equivalence for every possible Lean program.

### Checking a fresh reading

Choose a small specification outside the published examples. Record its
expected behaviour from the book before running Reglur. For `reach`,
predict the complete report, paste the suggested scenarios before
`declare_rulebook`, and replay them. Check the actual requests and responses,
not only the target counts. If a reader has to guess, add the missing
requirement to the relevant chapter and check it against the implementation.

## Reading the evidence

Try **Reversing the
requirements does not resolve a conflict.** Neither order gives one rule
priority over the other. Then open **With a maximum of 1, Reglur accepts a
minimum of 1 and rejects a minimum of 2.** Expand both rows to inspect the declarations.
The model supplies the expected response in each example. The driver reports
the actual response during a run.

Follow the **Illustrates** link from the conflict example. The rule links
to its executable check and to the proof for every list of requirements.
The [evidence rules](ReglurSpec/Evidence.lean) specify what earns each link.
The [edition checks](ReglurSpec/Edition.lean) inspect those links for every
published requirement. The 16 checks selected for the driver cover the five
actions. The other requirements include build checks, compatibility cases
and statements without linked evidence.

What does it mean for a rulebook to declare an entity? Its identity must
name one of its fields. That applies to **EntityDefinition itself**: each
entity declaration has a `name`, and `name` is its identity.

Start with [the domain](ReglurSpec/Domain.lean). A relationship has two
ends and a cardinality at each end. Its source and target must each name
one entity. Those references are themselves two Reglur relationships,
`sourceEntity` and `targetEntity`.

## What checks what?

1. [Inspection](ReglurSpec/Inspect.lean) reads the actual registered entity
   and relationship declarations under `ReglurSpec`, including their Lean
   fields, keys and bounds. `describe_domain% ReglurSpec` turns them into a
   `DomainDefinition` at build time.
2. [The validation rules](ReglurSpec/Validation.lean) describe when to accept
   a domain and when to reject it. `answer_is_forced` proves that, for any
   domain, only the expected response satisfies these requirements.
   Lean also checks that the reflected
   domain includes its own entity and relationship declarations and satisfies
   that predicate. The scenarios also try altered copies with missing fields,
   missing endpoints, duplicate names and impossible bounds.
3. [The driver](Driver.lean) runs Reglur's `domain_valid%` on those
   definitions. It uses the same field and bounds checks as the annotation
   handlers. It does not import the function that computes the expected response.
4. [The decision rules](ReglurSpec/Decisions.lean) ask whether to include a
   chapter. With both inclusion and omission available, the requirements can
   force one answer, allow either, or conflict. A second `answer_is_forced`
   proof covers every list of these requirements. The driver uses Reglur's
   `Rules.resolve` on the two alternatives, independently of the expected response.
5. [The book](ReglurSpec.lean) applies the matching rules to each observed
   action and response. These are the checks listed in the HTML edition.
   The build also checks that the domain at the end of the book is still
   the one exercised by the scenarios.

The [composition chapter](ReglurSpec/Chapters.lean) checks that the actual
table of contents has every declared chapter in scope, with its original
title and nearest enclosing parent, exactly once. These checks run during
the Lean build, separately from the driver. The book also checks ownership across files and ordinary
helper namespaces. Run `lake exe spec chapters` to see the hierarchy.

The [authoring and recording rules](ReglurSpec/Rulebooks.lean) describe
the book, the paths a scenario can follow and the single script a driver
can replay. [Inspection of the edition](ReglurSpec/Edition.lean) applies
them to this very book, including its generated vocabulary and examples.
The [behaviour](ReglurSpec/Behaviour.lean) and [execution](ReglurSpec/Execution.lean)
chapters state what the model and runner owe the reader. A published rule
can have no driver check. For instance, Lean proves the time budget directly
for every combination of step, scenario and run limits.

The [direct Lean tests](../tests/ReglurTests/) still
check the compiler's treatment of actual Lean source, including diagnostics.

## Run it

From the repository root:

```powershell
.\rulebook\run.ps1
```

Or, from this directory, to run just the self-check:

```sh
lake build spec subject
lake exe spec report reglur.html
lake exe spec laws
lake exe spec run .lake/build/bin/subject
lake exe spec laws .lake/build/bin/subject
```

On Windows add `.exe` to the driver path. The script regenerates the HTML
edition and checks that ignoring all but the first requirement causes a
failure on conflicting rules. The [snapshot checks](Validation.lean) submit
valid and invalid registers using the same course orders and seats. They
count matches independently and compare the results with the [validator](Validation/Driver.lean).
Disabling the upper bound must expose an order with twenty-one seats.
