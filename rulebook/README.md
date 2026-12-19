# Reglur's own rulebook

Open the [HTML edition](reglur.html) in a browser. Choose **Writing a
rulebook**, **From scenario to script** or **Running a script** in the
contents. A chapter includes its children. **Whole book** restores all
sections with the same item numbers.

Try **Reversing the
requirements cannot resolve a conflict**. Neither order gives one rule
priority over the other. Then open **Accept a range of 1 to 1 but reject a
range of 2 to 1** and expand the two rows to inspect the actual declarations.
The responses in the book are the model's predictions.

Follow the **Illustrates** link from the conflict example. The rule links
to its executable check and to the proof for every list of requirements.
The [evidence rules](ReglurSpec/Evidence.lean) specify what earns each link.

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
   domain, exactly the predicted response satisfies these requirements.
   Lean also checks that the reflected
   domain includes its own entity and relationship declarations and satisfies
   that predicate. The scenarios also try altered copies with missing fields,
   missing endpoints, duplicate names and impossible bounds.
3. [The driver](Driver.lean) runs Reglur's `domain_valid%` on those
   definitions. It uses the same field and bounds checks as the annotation
   handlers. It does not import the rulebook's prediction.
4. [The decision rules](ReglurSpec/Decisions.lean) ask whether to include a
   chapter. With both inclusion and omission available, the requirements can
   force one answer, allow either, or conflict. A second `answer_is_forced`
   proof covers every list of these requirements. The driver uses Reglur's
   `Rules.resolve` on the two alternatives, independently of that prediction.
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
failure on conflicting rules. It also runs the
[shop fixture](Fixtures/README.md) and checks that deliberately disabling
a bound produces the expected counterexample. That fixture exercises the
validation of *instances* rather than the declarations that describe them.
