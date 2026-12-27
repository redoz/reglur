# Deriving behaviour from rules

When a customer withdraws 30 from an account holding 100, the rules say
the customer gets paid and 70 remains. You can state the accounting
identity once and let Lean work out the subtraction.

A **decision** gives an answer for every input and proves that the
selected rules permit exactly that answer. Its scope is the answer type.
For a reply alone the proof says nothing about the balance afterwards.
For a reply and an observed balance it covers both.

## Withdraw from an account

The [working example](../tests/ReglurTests/Fixtures.lean) starts with
an account whose only field is `balance`. The customer supplies `amount`.
The context adds the starting balance. A possible answer pairs the
response with the resulting account.

```lean
@[action "withdraw {amount}"]
structure Withdraw where
  amount : Nat

structure Withdrawal extends Withdraw where
  balance : Nat

abbrev Effect := Reglur.Effect Model Returned

@[rule "Refuse an overdraft without taking any money"]
def refuseOverdraft (request : Withdrawal) (effect : Effect) : Prop :=
  request.amount > request.balance
    → effect.returned = .insufficientFunds ∧ effect.after.balance = request.balance

@[rule "Pay an affordable withdrawal and deduct exactly the amount requested"]
def payWithdrawal (request : Withdrawal) (effect : Effect) : Prop :=
  request.amount ≤ request.balance
    → effect.returned = .paid ∧ effect.after.balance + request.amount = request.balance

def withdrawals := rules_for% [refuseOverdraft, payWithdrawal]

@[decision "The balance and requested amount determine the reply and the remaining balance."]
def payment : Reglur.Decision withdrawals := by derive_decision
```

`rules_for%` selects requirements by declaration. All selected rules must
hold, in any order. `derive_decision` constructs the function and its
proof. `@[decision "…"]` publishes the result alongside other proofs, with
links to the governing rules and back. You can leave off the attribute for
a private calculation.

For a decision that covers only a reply, choose explicitly what to do
with the state and announcements. For instance, [Reglur's own book](../rulebook/ReglurSpec/Operations.lean)
has one rule per requested report format. The [handler](../rulebook/ReglurSpec/Validation.lean)
uses `readOnly` to preserve the model and send no announcements:

```lean
def publicationRules := rules_for% [htmlEdition, typstEdition]
def editionDetermined : Reglur.Decision publicationRules := by derive_decision

@[handler]
def Model.publishReport (model : Model) := Commands.editionDetermined.readOnly model
```

In the withdrawal example, these are the results of running `payment`:

| Balance | Amount | Applicable rule | Reply | Balance afterwards |
| ---: | ---: | --- | --- | ---: |
| 100 | 30 | `payWithdrawal` | `paid` | 70 |
| 100 | 100 | `payWithdrawal` | `paid` | 0 |
| 100 | 150 | `refuseOverdraft` | `insufficientFunds` | 100 |

Use the same observer to run the model and to read the account reported
by the system under test (SUT):

```lean
@[observer]
def account : Reglur.Observer Model Model where
  name := "account"
  sees := id

def withdrawal := account.context fun request before => Withdrawal.mk request before.balance

@[handler]
def Model.pay := withdrawal.silent payment

declare_actions
deriving instance Lean.FromJson for Action

def withdrawalChecks := withdrawal.effects withdrawals Action.input.withdraw
```

`silent` works when the observer sees the whole model unchanged and
announcements have type `Reglur.Silent`. There are no values of this
type, so the list of announcements must be empty. A refusal by itself
implies nothing about changes or announcements.

Select `withdrawalChecks` in `laws` to check observed effects. Each
requirement keeps its own identity and verdict. The checks read the
actual reply and the observed balance afterwards. They can detect a fee
charged on refusal or a short debit on success. A model proof alone
records no evidence about the SUT.

## Claim a course seat

If a learner tries to claim their own seat again, two things are true:
the invitation is used and the seat is taken. The [Courses rules](../rulebook/Courses/Enrolment.lean)
give the invitation priority. The learner hears “already enrolled”.

```lean
@[rule "Refuse unknown and used invitations before checking for a missing or occupied seat."]
def reply (c : Claim) (result : Result) : Prop :=
  result.returned =
    if c.code ∉ c.issued.codes then .invalidInvitation
    else if c.before.seats.any (·.invitation == some c.code) then .alreadyEnrolled
    else match c.chosen with
      | none => .missing
      | some s => if s.allocation = .claimed then .seatTaken else .enrolled c.seat
```

`Result` is `Reglur.Outcome Register Response Notice`. The allocation
rule uses the reply to determine the register. A third rule requires
silence. All three are needed to determine this answer.

```lean
def outcomes := rules_for% [reply, allocation, silent]

@[decision "A claim determines the reply, the course register and all announcements."]
def enrolment : Reglur.Decision outcomes := by derive_decision

def context := (orders.context fun (seat, code) => Claim.mk seat code).reading invitations
```

The request supplies the seat and invitation code. The `orders` observer
supplies the register before and after the claim. `reading invitations`
adds the invitation history to the input. The [action](../rulebook/Courses/Actions.lean)
states where the resulting register goes:

```lean
@[action "claim seat {seat} with invitation {code}"]
def claim (m : Model) (seat : Nat) (code : Invitation) : Outcome :=
  context.perform enrolment m (seat, code) fun register => { m with register }
```

Lean checks that reading the updated model with `orders` recovers the
register the decision chose. A direct field update proves this by
reflexivity. A more complex update may need a proof as the final argument
to `perform`. The record update preserves the rest of the model. The decision proves
what happens to the register, reply and announcements. It makes no claim
about unobserved data in the SUT.

Select `context.checks outcomes Action.input.claim` in the book's `laws`.
The observer views, action, reply and notices need `Lean.FromJson`
instances. Missing views and unreadable values stop the check. In
particular, a `quickly` step skips slow observers, so make sure the
preceding step supplies the observations needed for the next request.
The first before-view comes from the starting model.

Prefer `observer.context` and `reading` to constructing `Context` directly.
If you supply `prepare` and `read` yourself, keep them in agreement:
given the same request and views they must build the same input.
`perform_sound` covers the model update. The decoder still needs tests
against real observations.

The [scenario](../rulebook/Courses/Scenarios.lean) for a repeated claim
checks the order of reasons. The weaker use-case requirements `eligible`,
`enrolled` and `refused` stay available as independent checks. The
theorem `enrolmentClaims` proves that every decision satisfies all three.
The last-seat race still allows either
learner to win. A `together` group has a single resulting observation;
use [group checks](declarative-rules.md#simultaneous-requests) for claims
about the group. Individual checks skip it.

## When the rules leave a choice

The [diagnostic examples](../tests/ReglurTests/Decision.lean) deliberately
make payment and refusal overlap at 100. Try the following in their
namespace:

```lean
#eval overlap.diagnose 100 [.paid, .refused]
#eval (rules_for% [pay]).diagnose 101 [.paid, .refused]
#eval overlap.diagnose 100 [.paid]
```

1. Both replies are excluded. The conflict report names the rule that
   rejects each reply.
2. Both replies are permitted. These two witnesses establish ambiguity
   for that input. Some requirements deliberately leave choices open.
3. Only one candidate was tried. Finding no match in this sample cannot
   establish a conflict.

`diagnose` tries to prove by cases that the list covers the answer type.
You can supply `.exhaustive proof` yourself or request `.sample`. When
coverage is unknown, the result stays relative to the supplied answers.
Even an exhaustive check for one input says nothing about other inputs.

## What Lean can derive

Start with equalities for the answer or its fields, conjunctions and
decidable conditions on the input. Equations can refer to other result
fields. The tactic splits input conditions, substitutes known fields,
then verifies every applicable condition. For natural numbers it can
solve `x + a = b` when it can establish `a ≤ b`.

Guards on a candidate answer currently need a separate proof. For
example, a rule saying “if the answer is paid, the amount was affordable”
can serve as an independent check. General logical constraints can determine an answer that the tactic
cannot find. For example, two inequalities can force equality. A failed
derivation leaves the question open. Keep the rules as checks, or supply
the function and proof directly as in the
[two bounds example](../tests/ReglurTests/DecisionPublication.lean).
Both use the same `Reglur.Decision` type.

The reader can list replies for a decision that splits on the sole
enumerated field of a request. More complex inputs may have a proved
decision without a response diagram. Follow **Model decisions** to see
the proof and the rules.

For `d : Reglur.Decision rules`, the proof `d.exact input answer` states
`rules.permits input answer = true ↔ answer = d.determine input`.
`d.sound` establishes permission and `d.unique` gives equality for any
permitted answer. `d.silentExact` lifts this result to a silent outcome
when the effect covers the full model.

In [Banking](../examples/banking/Banking/Model.lean), retrying a transfer
uses the recorded receipt and the decision derived from `replay`. A new
transfer still uses an explicit calculation. Its [independent requirements](../examples/banking/Banking/Rules.lean)
check the amounts, account identities, transaction and receipt. They
remain useful without requiring a proof that they specify every field.
