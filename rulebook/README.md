# Reglur's own rulebook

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
2. [The rules and scenarios](ReglurSpec/Validation.lean) describe a
   well-formed definition in ordinary Lean. Lean checks that the reflected
   domain includes its own entity and relationship declarations and satisfies
   that predicate. The scenarios also try altered copies with missing fields,
   missing endpoints, duplicate names and impossible bounds.
3. [The driver](Driver.lean) runs Reglur's `domain_valid%` on those
   definitions. It uses the same field and bounds checks as the annotation
   handlers. It does not import the rulebook's prediction.
4. [The book](ReglurSpec.lean) ties the scenarios and outside laws together.
   The build also checks that the domain at the end of the book is still
   the one exercised by the scenarios.

The [composition chapter](ReglurSpec/Chapters.lean) checks that the actual
table of contents has every declared chapter in scope, with its original
title and nearest enclosing parent, exactly once. The [decision examples](ReglurSpec/Decisions.lean)
exercise contradictory and incomplete requirements. The book also checks ownership across files and ordinary
helper namespaces. Run `lake exe spec chapters` to see the hierarchy.

These checks cover the shape of declarations. They do not prove
the validator correct for every possible input, or inspect the bodies of
rules, laws or proofs. The [direct Lean tests](../tests/ReglurTests/) still
check the compiler's treatment of actual Lean source, including diagnostics.

## Run it

From the repository root:

```powershell
.\rulebook\run.ps1
```

Or, from this directory, to run just the self-check:

```sh
lake build spec subject
lake exe spec laws
lake exe spec run .lake/build/bin/subject
lake exe spec laws .lake/build/bin/subject
```

On Windows add `.exe` to the driver path. The script also runs the
[shop fixture](Fixtures/README.md) and checks that deliberately disabling
a bound produces the expected counterexample. That fixture exercises the
validation of *instances* rather than the declarations that describe them.
