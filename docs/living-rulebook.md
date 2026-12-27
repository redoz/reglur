# The rulebook as a living specification

Design notes, updated 25 December 2026. For what you can write today, see
[Writing a rulebook](writing-a-rulebook.md) and [Describing a domain](domain.md).

**The rulebook is the product. The test suite is a consequence.**

The same principle applies to [diagrams](diagrams.md). When a reader's
question cannot be answered, investigate what the book leaves unspecified
and what Reglur cannot yet derive from Lean.

Someone deciding how a queue should work ought to be able to open the
rulebook and find this promise:

> While the run is accepting tests, a test may be left waiting only if all
> places are taken or it cannot run alongside the tests already running.

Suppose three places are free and the first ten tests in line are blocked.
Must the eleventh start if it fits? Yes. We can answer that without anyone
having thought to write an eleventh-test scenario.

That is what we want beyond BDD. A scenario shows one path. A law can say
something about all paths at once. Both should be readable enough for someone
to say, “Hang on. We want the first test to keep its place, even if a slot
sits empty.”

## Which rulebooks we use as examples

**[Reglur’s own rulebook](../rulebook/README.md) is the primary example.**
Use it to demonstrate the full range of Reglur’s capabilities. A reader
should be able to follow a question like “What happens if the driver stops
halfway through a run?” from the run’s lifecycle to the rule, a scenario
and the result of checking Reglur itself. If a capability is hard to
demonstrate here, investigate what makes it hard before adding another
example domain.

**[Appointments](../examples/appointments/) is the approachable introduction.**
Readers already know what it means to book a time. Start with someone
booking an opening, then ask what happens if two people try to book it
at once. Can a 45-minute appointment fit before the next booking? Who
may cancel it? Exactly when is a reminder due? Readers can judge the
answers without learning Lean. Keep the rules and scenarios as detailed
as these questions require.

Use focused regression tests for edge cases that need a separate setup.
Before retiring another example, preserve any unique checks it provides,
including those that run against a real system through a driver.

## What goes in a rulebook

| Name | Question it answers |
| --- | --- |
| Domain | What things exist, what do they mean and how do they relate? |
| Chapter | Where do I look for a particular capability? |
| Action | What can we ask the system to do? |
| Rule | In these circumstances, what should happen? |
| Law | What must hold in every case it applies to? |
| Scenario | Can you show me an example? |
| Proof | Why do the rules uphold this law? |

A **driver** connects the rulebook to a system under test (SUT). It lives
outside the book. Routes, status codes and other details of how to talk to
that system belong there. **Vocabulary** keeps its existing meaning: the
[description used to generate drivers](vocabulary.md).

## Actions and fixtures

An **action** exercises behaviour. A **fixture** establishes a situation.
Both are typed steps in a scenario. We use “action” for the capability
itself; there is no separate “operation” to declare.

An `@[action]` structure names the request and its inputs. Rules can use
that type before there is an executable model. A separate `@[handler]`
function supplies the expected outcome for the model. It can use a
[decision derived from the rules](deriving-handlers.md). Its name is private to the
model's design: changing it does not rename the step or the driver method.
The [combined form](writing-a-rulebook.md#actions) remains useful for
small examples.

```lean
givenAccount (balance := 100)
let result ← withdraw (amount := 150)
expect result = .insufficientFunds
```

In this [example](../tests/ReglurTests/Fixtures.lean), `givenAccount` is setup. The Lean fixture puts the account
in the model. The driver fixture establishes it in the SUT however it can.
`withdraw` is the action whose behaviour the rules describe. If we wanted
to check how accounts are opened, we would call the `openAccount` action
instead. Successfully setting up an account tells us nothing about whether
opening one works.

Reglur generates typed driver signatures for both kinds of step from the
same vocabulary. The driver author implements them. The runner records steps
in Lean and replays them against the driver. Fixtures appear in stories as
setup, outside the list of business capabilities.

## Organisation and scope

Organise chapters around capabilities. A book and each of its chapters can
have domain definitions, rules, laws, scenarios and further chapters. Global
is a scope, not a separate kind of rule or law.

```text
Banking
  Domain: customers, accounts, money
  Rules: record every successful transaction
  Laws: account numbers are unique
  Accounts
    Opening
    Closing
  Payments
    Transfers
    Refunds
```

**Ownership and applicability are different.** Accounts owns “A closed
account cannot receive money.” Payments must respect it when transferring
money. The law should be written once. A scenario can open an account,
close it and try to pay into it without belonging to three chapters.

Use Lean for composition. Imports determine dependencies, namespaces organise
names, and ordinary visibility controls reuse. A namespace can be reopened
in several files. Moving a declaration between files should not change what
it means. Reglur supplies the meaning of chapters and scope.

- Laws accumulate. A chapter cannot weaken a law that applies to it.
- Compose rules explicitly. Every selected rule must permit the answer.
  If none of the offered answers qualifies, the requirements conflict for
  these alternatives. If several qualify, the answer is ambiguous.
- A reader should be able to find the rules and laws that apply to a
  capability, including those owned elsewhere, then follow them to examples,
  proofs and evidence from the SUT.

## Reading one chapter

The HTML edition is one offline file. **Whole book** shows all sections.
Choosing a chapter narrows those sections to the chapter and its children.
Related entities stay together in their diagram. A link can cross a chapter
boundary: the chapter that owns an example need not own the rule it
illustrates. Item numbers refer to the whole edition in either view.

Try [Running a script](https://redoz.github.io/reglur/#chapter-ReglurSpec.Execution)
in Reglur's own book. The same script can be run many times. The lifecycle
shows how a run can finish, the rules distinguish the possible verdicts,
and the proofs state precisely what was established.

## Writing the specification

Extend Lean where a little structure makes a claim easier to read or write.
Keep ordinary Lean expressions, types, definitions and proofs available.
Names must be introduced explicitly. A reader should never have to guess
which names a macro put in scope. Use named inputs for steps with several
arguments.

The hard part is making the **checked claim itself** readable. A friendly
title can drift away from the proposition beneath it. Keep long proofs out
of the reader's way; see the separation between
[admission laws](../examples/raun-admission/Admission/Laws.lean) and
[their proofs](../examples/raun-admission/Admission/Proofs.lean).

State intent. In admission, what matters is whether a group can run together,
not the order in which a particular loop inspects resources. A model earns
its place when it makes the behaviour easier to understand than the code.

### One meaning, two ways to write it

Start with annotated Lean. Give each annotation a precise meaning, then let
the more readable syntax expand to those same declarations. An author should
be able to mix the two forms in one chapter. For example, the proposed
shorthand on the left below would mean exactly the working Lean on the right:

```text
entity Customer where           @[entity id]
  identity id : CustomerId      structure Customer where
  name : String                   id : CustomerId
                                  name : String
```

Lean checks the declarations and proofs. Reglur records what the annotations
mean for the rulebook. Keep that information available across imports so that
tools can explain a relationship, draw a lifecycle or trace a requirement
without having to interpret the author's prose.

## What we decided about the Domain

**Domain** is the name readers see. It covers both the things a business
talks about and the relationships between them. The [banking example](../tests/ReglurTests/Banking.lean)
and [orders example](../tests/ReglurTests/Lifecycle.lean) exercise the first
working annotations.

| What works today | What it means |
| --- | --- |
| `@[value]` | Money has a value, with no identity separate from that value. |
| `@[entity number]` | Two records with the same account number describe the same account even if their balances differ. Lean equality still compares the whole record. |
| `@[relationship …]` | Each side has its own bounds. `.manyToOne` is the shorthand for exactly one match per source and any number per target. |
| `@[domain]` | A snapshot lists the entities present at one instant. |
| `@[lifecycle Order.status]` | A finite graph describes where an order starts, which changes are permitted and which states are terminal. |

`domain_valid% bank [ownership]` is a proposition about **one snapshot**.
It checks uniqueness of every entity key and the named relationships.
Selecting relationships explicitly means importing another chapter cannot
silently change the claim. It is still possible to describe an invalid bank
and show what is wrong with it.

### Write a requirement once

Suppose a payment amount must be positive. If we have already written
`payment.amount > 0`, why write it again as both a constraint and an
invariant? **Use laws.** We have no separate `@[constraint]` annotation
planned. What matters is which payments the claim covers, and when:

- A **domain law** can describe a valid recorded payment. That need not
  prevent a scenario from submitting a request for zero and testing refusal.
- An **invariant** says a property holds in every reachable state. Reuse the
  payment predicate for every recorded payment in those states.
- A **transition law** relates before and after. A refused payment leaves
  both balances unchanged.
- A **temporal law** speaks about a history. Once an account closes, it
  stays closed.

The same principle applies to declarations that imply laws. Derive key
uniqueness, relationship bounds and permitted changes from the Domain rather
than making the author restate them. **Deriving the claim is not proving it.**
Unique keys in each snapshot, for instance, do not imply that an account
number is never reused. That needs a separate history law.

### Lifecycles and rules

Call the domain concept a **lifecycle**. A state machine is how we represent
it. The lifecycle says an approved order may become shipped. A rule says
what causes it to ship and under what conditions. A law can relate separate
lifecycles: an order must be paid when it ships. We need not enumerate every
combination of payment, fulfilment and delivery states.

Today the build checks the field and enumeration, graph reachability and
terminal states. `Allows` checks one arrow; `ValidHistory` checks a sequence
starting at creation, allowing repeated observations of the same state.
Neither collects observations from the SUT. If the driver misses intermediate
changes, seeing a draft and later a delivered order does not establish that
approval was skipped.

Named transitions and guards are ideas to try. A path through the arrows
need not be possible once guards apply. Exploration could try both sides of
a guard, attempt forbidden changes and find journeys to particular states.

## Banking sketch: transfers

The [banking rulebook](../examples/banking/README.md) now implements this
example in Lean. The shorthand below is still a sketch. Assume distinct
accounts, a positive amount, one currency and no fees. Start with ordinary
Lean definitions for domain concepts:

```lean
def Account.canAfford (account : Account) (amount : Money) : Prop :=
  amount ≤ account.balance
```

Then try giving common statements a little structure:

```lean
chapter "Transfers"

rule "A transfer requires sufficient funds"
  given (source : Account) (amount : Money)
  when ¬source.canAfford amount
  reject .insufficientFunds

rule "A successful transfer moves the requested amount"
  given (source destination : Account) (amount : Money)
  on success
  ensure source.balance decreasesBy amount
  ensure destination.balance increasesBy amount

law "A transfer conserves money"
  given (source destination : Account)
  across transfer
  unchanged (source.balance + destination.balance)
```

Jane has 100 and John has 50. Jane pays John 30. Their balances should be 70
and 80. Moving only 20 would still satisfy conservation. Refusing every
transfer would satisfy it too. We need the rule about the amount **and** a
rule saying when a transfer must succeed.

Other ideas to try: `always` for invariants, `whenever` for a condition,
and `once … always …` for promises such as “A closed account stays closed.”
Choose the meaning before choosing the keywords.

## Using the book to drive development

Apply this to Reglur itself. [Reglur's own rulebook](../rulebook/README.md)
starts with domain validation. For each new capability, specify the promise,
show how it can fail, then check the implementation against it. Keep direct
Lean tests and proofs alongside it so that the runner is not its own only
judge.

Change a requirement first. Explore its consequences, check the proofs and
review the examples. Run it against the current SUT to get a counterexample.
Change the implementation and run it again. The same book can guide a human
developer or an AI agent while the people deciding the behaviour retain
ownership of the specification.

Keep two kinds of evidence distinct:

- **Proved about the rules:** Lean checked the claim for every case covered
  by the theorem and its assumptions.
- **Observed in the SUT:** the driver exposed enough to check the claim on
  the runs tried. Passing those checks does not prove the SUT correct.

For [invariants and transitions](declarative-laws.md), a Lean proof and an
executable check can now use the same proposition. Some claims cannot be
decided from a finite run. A reader needs to know what was actually checked.

## Roadmap

The existing runner, drivers, proofs, outside laws, scenarios, exploration
and counterexamples give us a way to try the design against real systems.
The following work connects those pieces to the living rulebook.

1. **Cardinality, implemented.** [Name each side](domain.md#how-many-matches)
   and give it inclusive bounds, with an optional upper limit.
2. **Laws from the Domain, first version implemented.** `domain_laws%`
   derives named checks for an observer's keys and explicitly selected
   relationships and lifecycles. [Reglur's own domain](../rulebook/ReglurSpec/Domain.lean)
   also describes entity and relationship declarations as data. The book
   reads its own declarations from Lean and checks the same requirements
   against them. Extend this description as the book grows.
3. **Chapters and subchapters, first version implemented.** [Chapters](chapters.md)
   record ownership and direct references across namespaces. Applicability
   still belongs to the rules and laws themselves. Try a global rule and a
   law owned by one chapter that constrains another.
4. **Declarative rules and laws.** [The first implementation](declarative-rules.md)
   checks the table of contents against requirements on the assembled book.
    The [transfer chapter](../examples/banking/Banking/Rules.lean) covers
    success, refusal, invariants and changes. History laws remain to explore.
5. **Readable syntax.** Add shorthand over the annotated definitions once we
   know what they mean. Test whether a reader can challenge a requirement
   without reading its proof.
6. **Living documentation.** [The reading edition](https://redoz.github.io/reglur/banking.html)
   shows the domain, lifecycles, rules, laws and model examples. Next,
   link requirements to proofs and observed results. A reader changing a
   cancellation deadline should be able to find which other promises might
   be affected.

### Reading a checked requirement

The title records the author's intent. [The English renderer](../Reglur/Reading.lean)
reads the elaborated Lean expression independently of the title. It uses
short sentences, consistent domain terms and one requirement per sentence,
inspired by ASD-STE100. This is a controlled subset of English, not a claim
of conformity to the standard.

For example, the account status rule equates the next ledger with the
request's result. The renderer follows that definition, checks which fields
the constructor copies and identifies the account by its registered key.
It can then name the fields that must stay the same. For decisions, it
specialises Lean's pattern matches and keeps the order of the conditions.
Equality of lists includes order. A requirement for a matching record does
not by itself guarantee uniqueness.

The renderer recognises specific forms of record updates, list comparisons,
bounded quantifiers, conditional responses and comparisons across snapshots.
It uses the names of fields and predicates as domain vocabulary. If part
of a requirement is unsupported, the reader gets the Lean statement rather
than a partial explanation. The English is a reading aid, not a second
specification or a proof of equivalence.

### Cardinality examples

Keep the relationship predicate (“which pairs match?”) separate from the
bounds (“how many matches must each member have?”). Count from both ends.
These are examples to design against, not new syntax:

| Relationship | For each left-hand entity | For each right-hand entity |
| --- | --- | --- |
| Account → Customer | Exactly one owner | Zero or more accounts |
| Department → Employee | At least one employee | Exactly one department |
| Order → Order line | Between 1 and 20 lines | Exactly one order |
| Person → Active passport | At most one active passport | Exactly one holder |
| Student → Course | Zero or more courses | Zero or more students |

The [order checks](../tests/ReglurTests/Cardinality.lean) try zero, the
bounds themselves and just beyond each bound. In particular,
an order with no lines must fail even though there are no matching pairs to
inspect. A customer with no accounts must pass. Preserve the meaning of the
existing ownership example.

### What the transfer chapter taught us

1. The action supplies the requested amount; the ledger supplies the balances.
   The [book](../examples/banking/Banking.lean) still has to unpack each
   action and put its fields into a request alongside the preceding view.
   Can we derive that binding from the action structure?
2. The bank gives one reason for refusal. Its priority is a business decision
   in `Request.refusal`, independent of the order of the rules.
3. `conservesMoney` works in both a proof and a driver check. It requires a
   view of the whole ledger. The negative control moves too little between
   accounts without changing the total, so only checking that law would
   miss the error.

## How to judge a proposed feature

- Does it clarify what we agreed the system should do?
- Does it help us find contradictions or show that the requirements fit together?
- Does it help establish whether the SUT keeps those promises?
- Can someone understand and challenge the specification without being a Lean expert?
