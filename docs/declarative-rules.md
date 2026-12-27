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

## Share the inputs of related rules

In the [banking rules](../examples/banking/Banking/Rules.lean), six rules
describe the same transfer. Declare their parameters once, in order:

```lean
section FirstTransfer
variable (request : Request) (effect : Effect)

@[rule "For a new reference, send the money if every check passes. Otherwise give the first reason for refusal."]
def decision : Prop :=
  effect.returned = request.refusal.getD .transferred

@[rule "A refusal leaves customers, accounts and transactions unchanged"]
def refusalIsHarmless : Prop :=
  effect.returned ≠ .transferred →
    effect.after.customers = request.before.customers ∧
    effect.after.accounts = request.before.accounts ∧
    effect.after.transactions = request.before.transactions

#eval Reglur.preview ``refusalIsHarmless
end FirstTransfer
```

Lean includes only the variables each definition uses. If a rule ignores
the request or the effect, write both parameters on that rule explicitly.
After `end FirstTransfer`, the rules remain available by name.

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
For a readable explanation use `rules.diagnose input answers`. It names
two permitted answers or the rules excluding each candidate, and
distinguishes a [sample from a complete search](deriving-handlers.md#when-the-rules-leave-a-choice).

## Checking the system under test

The [withdrawal example](../tests/ReglurTests/Fixtures.lean) asks whether
the system paid the requested amount and debited the account correctly.
`Reglur.Effect Model Returned` pairs the reply with the account observed
afterwards. The rule says how the amounts must add up:

```lean
@[rule "Pay an affordable withdrawal and deduct exactly the amount requested"]
def payWithdrawal (request : Withdrawal) (effect : Effect) : Prop :=
  request.amount ≤ request.balance →
    effect.returned = .paid ∧ effect.after.balance + request.amount = request.balance
```

Use the [same context as the executable decision](deriving-handlers.md)
to connect the rules to the action and the observer:

```lean
def withdrawals := rules_for% [refuseOverdraft, payWithdrawal]

def withdrawal := account.context fun request before => Withdrawal.mk request before.balance

-- After declare_actions
def withdrawalChecks := withdrawal.effects withdrawals Action.input.withdraw
```

Add `withdrawalChecks` to the book's `laws`. The observer's view, action
and reply need `Lean.FromJson` instances. The checks use the observed
balance, including after setup. They skip `together` groups because there
is no separate balance after each action. An unreadable reply to a selected
action is an error.

The example proves `withdrawal_follows_rules` for every starting balance
and amount. It also checks two faulty replies: taking a fee on refusal and
deducting too little on success. Both would pass a law saying only that
the balance cannot increase.

### Binding directly to requests

When the input is the request itself, use the projection generated by
`declare_actions`. For example, `rules.onRequest account Action.input.withdraw`
checks rules over `Withdraw` and `Effect` without reading a prior balance.
`Action.input.withdraw` returns `some request` for a withdrawal and `none`
for every other step. For a function declaration the projection gives the
sole argument, a tuple in argument order, or `()` for a parameterless action.
Events work the same way.

### Simultaneous requests

Use `onGroup` to check a whole `together` step. The first function selects
the input from the requests and the preceding observation. The second
receives replies in request order and the single resulting observation.
See the [ticket example](../rulebook/Conformance.lean) for a check that
accepts either winner and rejects two grants or two refusals.

The book labels the model replay in written order. A group has no single
expected reply. An observer's before and after views appear when they
agree across all possible orders. Later steps regain their expected replies
as soon as those replies agree, even when some views still differ.

### Custom observations

`rules.laws observe` produces one outside law per rule, using the rule's
title in reports. `observe` reads the input and answer from a `Reglur.Seen`
step. Return `none` for an unrelated step and an error for an unreadable
one. See the [deposit example](../tests/ReglurTests/Rules.lean).

These rules constrain outcomes. A scenario that needs to predict a specific
next model uses the [action's handler](writing-a-rulebook.md#actions).
When the rules determine one answer, [derive it and its proof](deriving-handlers.md).
