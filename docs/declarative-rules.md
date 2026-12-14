# Rules that describe an answer

When Reglur assembles a rulebook, every chapter in scope should appear in
the table of contents under its declared title. That says nothing about
how to build the table, or which chapter should come first.

Here is the rule in [Reglur's own book](../rulebook/ReglurSpec/Chapters.lean):

```lean
@[rule "Every chapter in scope appears under its declared title"]
def includeChapters (input : Assembly) (contents : Contents) : Prop :=
  ∀ c ∈ input.inScope, ∃ entry ∈ contents, entry.name = c.name ∧ entry.title = c.title
```

The first argument gives the circumstances, here the declarations in scope
and the root namespace. The second is a proposed answer. Both names are
ordinary Lean parameters. For an operation that changes state, the input
can include the state before it, and the answer can include the state
afterwards. The definition remains a proposition you can use in proofs.

## What did we leave open?

The rule above would allow extra chapters and duplicates. Two more rules
close those gaps. Choose the rules explicitly:

```lean
def assemblyRules := rules_for% [includeChapters, onlyDeclared, placeChapters]
```

`assemblyRules.permits input contents` checks that all three hold. The
rules must agree on their input and answer types and Lean must be able to
decide each proposition. Imports and chapter membership do not add rules
to this list. None takes precedence.

The [self-check](../rulebook/ReglurSpec.lean) reads the declarations before
assembly and checks the resulting contents afterwards. Reversing the list
still meets these requirements. Dropping a chapter, inventing one, changing
a title, duplicating a chapter or losing a parent does not.

## When there are only a few possible answers

`rules.resolve input answers` asks which of the supplied alternatives meet
all the requirements. It returns `.unique answer`, `.ambiguous` if several
distinct answers fit, or `.conflict` if none fit. Repeating an answer does
not make it ambiguous. For a yes/no question supply `[true, false]`.

The result is relative to that list and that input. If you omitted an
answer, `.conflict` might mean the missing answer was the right one.
Multiple answers can also be deliberate. See the [decision examples](../rulebook/ReglurSpec/Decisions.lean).

## Checking the system under test

`rules.laws observe` produces one outside law per rule, using the rule's
title in reports. `observe` reads the input and answer from a `Reglur.Seen`
step. Return `none` for an unrelated step and an error for an unreadable
one. See the [deposit example](../tests/ReglurTests/Rules.lean).

These rules constrain outcomes. A scenario that needs to predict a specific
next model still uses an `@[action]` definition.
