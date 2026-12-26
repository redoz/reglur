# Describing a domain

What makes two accounts the same account? What makes two amounts of money
the same amount? The distinction matters when Jane pays someone. Her balance
changes, but she still has the same account.

Here is the [banking example](../tests/ReglurTests/Banking.lean) in Lean.

```lean
import Reglur

namespace Banking

@[value]
structure Money where
  pennies : Nat

@[entity id]
structure Customer where
  id : Nat
  name : String

@[entity number]
structure Account where
  number : Nat
  owner : Nat
  balance : Money

@[relationship .manyToOne]
def ownership (account : Account) (customer : Customer) : Prop :=
  account.owner = customer.id

@[domain]
structure Bank where
  customers : List Customer
  accounts : List Account

end Banking
```

## What the annotations mean

- `@[value]` names a domain type with no separate identity. Use ordinary
  Lean equality. This annotation records the distinction for tools; it adds
  no constraints.
- `@[entity number]` names the field that identifies an account. Compare
  `a.number = b.number` for identity and `a = b` for equality of the whole
  record. Account numbers must be unique within a snapshot. Whether a number
  may ever be reused is a separate law about the history of the bank.
- `@[relationship .manyToOne]` gives the direction by argument order. Each
  account must match exactly one customer. A customer can match any number
  of accounts, including none. The predicate says what counts as a match.
- `@[domain]` describes a snapshot. Each field is a list of entities, with
  at most one list per entity type. Two lists of accounts would leave it
  unclear where to look for an account.

## Choosing the snapshot

If the whole model is observable, use it as the snapshot. In
[Banking](../examples/banking/Banking/Model.lean), `Ledger` is the model
and the observer returns it unchanged:

```lean
@[observer]
def ledger : Reglur.Observer Ledger Ledger where
  name := "ledger"
  sees := id
```

If the model needs extra state, put the snapshot in a field or compute it
from the model. In [Courses](../rulebook/Courses/Domain.lean), the model
also tracks invitations and learners. The orders observer exposes only the
register of orders and seats:

```lean
@[observer]
def orders : Reglur.Observer Model Register where
  name := "orders"
  sees := Model.register
```

You can also extend the snapshot. Lean then lets you write `m.seats`
directly and supplies `Model.toRegister` for the observer:

```lean
structure Model extends Register where
  nextInvitation : Nat := 100

@[observer]
def orders : Reglur.Observer Model Register where
  name := "orders"
  sees := Model.toRegister
```

Changing `nextInvitation` alone leaves this observation unchanged.
An observer can also return a summary, such as a total and a submission
flag. Use `@[domain]` only for views that group entity collections.

## Checking a snapshot

The annotations check the shape of the declarations at build time. They
leave us free to describe invalid data too. To ask whether a snapshot is
valid, write a proposition:

```lean
open Banking

def validBank (bank : Bank) : Prop :=
  domain_valid% bank [ownership]
```

This says that the customer ids are unique, the account numbers are unique,
and every account has exactly one owner in the bank. The list selects the
relationships to check. `domain_valid% bank []` checks keys alone. Importing
another chapter cannot quietly add a new obligation to `validBank`.

For `by decide`, Lean needs decidable equality on the keys and a way to
decide each constrained relationship. `ownership` compares two numbers,
so its definition is enough:

```lean
example : domain_valid% (Bank.mk [⟨1, "Jane"⟩] [⟨101, 1, ⟨100⟩⟩]) [ownership] := by decide
```

Reglur infers a low-priority `Decidable` instance when Lean can decide
the body of the relationship for any pair. You can supply an ordinary
instance yourself. A relationship can still be used in proofs without one.

The proposition is about one snapshot. It takes a proof to show that all
the rules preserve it, and observations from a driver to check it against
the system under test. Declaring a domain does neither automatically.

See [the checks](../tests/ReglurTests/Domain.lean) for examples of a shared
owner, duplicate keys, a missing owner and an ambiguous match.

## How many matches?

An order must have between one and twenty lines. Each line must belong to
exactly one order. Write the two bounds beside the predicate that says
which lines belong to which orders:

```lean
@[relationship (per order := .between 1 20) (per line := .exactly 1)]
def contents (order : Order) (line : Line) : Prop :=
  order.number = line.orderNumber
```

Read `per order` as “take one order and count its matching lines”. Read
`per line` the other way round. Use the predicate's argument names, in
order. Reglur checks both names and rejects a minimum above the maximum.

| Bound | Matches allowed |
| --- | --- |
| `.exactly 1` | One |
| `.atMost 1` | Zero or one |
| `.atLeast 1` | One or more |
| `.between 1 20` | One through twenty, including both ends |
| `.any` | Zero or more |

Use natural numbers for the bounds. For example, `.atMost 3` permits
zero, one, two or three matches. For `ownership` above, `.manyToOne` is
shorthand for `(per account := .exactly 1) (per customer := .any)`.

`domain_valid% shop [contents]` checks each order and each line, not just
the pairs that match. An empty order fails even if another order has
plenty of lines. A line with no order fails even if every order has enough
lines. A shop with neither orders nor lines passes: requiring the shop to
have an order would be a different law.

See the [boundary examples](../tests/ReglurTests/Cardinality.lean).

## How an entity changes

An order can be cancelled right up until it ships. Which changes of status
does that permit? In the [orders example](../tests/ReglurTests/Lifecycle.lean),
`Order` is an entity and `Order.status` has the enumeration type `Status`.

```lean
@[lifecycle Order.status]
def fulfilment : Reglur.Lifecycle Status where
  initial := .draft
  terminal := [.delivered, .cancelled]
  transitions := [
    (.draft, .submitted),
    (.submitted, .approved),
    (.approved, .shipped),
    (.shipped, .delivered),
    (.draft, .cancelled),
    (.submitted, .cancelled),
    (.approved, .cancelled)
  ]
```

At build time Reglur checks that the field belongs to an entity and has the
right type. Every state must be reachable from the initial state by following
the arrows. Terminal states have no outgoing arrows; every other state has
at least one. Rules can further restrict when a transition is available.

```lean
example : fulfilment.Allows .approved .cancelled := by decide
example : ¬fulfilment.Allows .shipped .cancelled := by decide
example : fulfilment.ValidHistory [.draft, .cancelled, .cancelled] := by decide
```

`Allows` asks about a single arrow. `ValidHistory` checks observations of
one order starting at creation. Seeing the same state twice is fine, even
after cancellation. The last observation need not be terminal.

Use this check only when every change is observed. If we see a draft today
and a delivered order tomorrow, we cannot tell from those two observations
whether it skipped approval. The annotation does not collect a history or
enforce the lifecycle on actions by itself.

## Deriving named laws

For an observer `inventory` of a domain snapshot, a rulebook can select
the declarations to check in its `declare_rulebook` block:

```lean
  laws := domain_laws% inventory [contents, fulfilment]
```

This derives a separate law for each key, each restricted side of `contents`,
and the `fulfilment` lifecycle. The view must decode from JSON and the
checks must be decidable. Use an observer available at every step: missing
or unreadable views are errors. An empty selection still checks keys.

`domain_step% before after [fulfilment]` gives the corresponding lifecycle
proposition for proofs. It matches entities by key, not list position.
New keys must start in the initial state. Existing keys may stay put or
follow one arrow. A disappearing key needs a separate rule if deletion is
restricted. The first comparison uses the rulebook's fresh view as `before`.
See the [lifecycle checks](../tests/ReglurTests/DomainLaws.lean).
