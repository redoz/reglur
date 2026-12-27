# Deriving handlers from rules

**Design proposal.** Today an author supplies a handler to run an action.
The proposal is to let Reglur derive that handler when the author’s rules
determine exactly one outcome for every input. The author writes the
business decision once, and Lean checks that the executable model captures
it exactly.

Consider two questions from existing rulebooks:

* With 100 in an account, what happens when I withdraw 30? The rules say
  I get paid and 70 remains. The handler repeats that decision.
* If I use my invitation again to claim the seat I already hold, should I
  hear “already enrolled” or “seat taken”? The handler chooses one. The
  claim rules allow both.

In the first case Reglur could save the author work. In the second it
could bring a product decision to the author’s attention before anyone
implements the system.

## One model of behaviour

An **action** names a request and its inputs. An **event** describes an
input that originates outside the actor’s request. Both can use the same
reasoning about outcomes.

A **rule** is a Lean proposition about an input and a possible answer.
A **decision** is the conjunction of the rules the author selects. If one
condition takes precedence over another, the rules must say so. Changing
their declaration order has no effect.

A **handler** takes the current model and a request and produces an
`Outcome`: the reply, the ordered announcements and the next model. A
derived handler and a handwritten one have the same type and run through
the same scenario machinery.

The author should be able to declare the request, discuss the rules and
revise the decision before supplying any executable model. Derivation
becomes relevant when the author wants to run the action.

## A withdrawal the rules already determine

The [withdrawal example](../tests/ReglurTests/Fixtures.lean) separates
what the customer supplies from what we know about the account. These
declarations work in Reglur today:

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
```

The author would associate `Withdraw` with `withdrawals` and supply the
starting balance from the model. That is all the information needed here.
The exact spelling of that association is open.

| Balance | Amount | Rule that determines the result | Reply | Balance afterwards |
| ---: | ---: | --- | --- | ---: |
| 100 | 30 | `payWithdrawal` | `paid` | 70 |
| 100 | 100 | `payWithdrawal` | `paid` | 0 |
| 100 | 150 | `refuseOverdraft` | `insufficientFunds` | 100 |

The rules express the debit as an accounting identity. A handler can
compute the balance by subtraction because the payment condition ensures
there is enough money. The equality case matters: withdrawing the entire
balance succeeds.

Here the model contains only the balance. Announcements have type
`Reglur.Silent`, which has no values, so the only possible list is empty.
We can account for every part of the outcome.

## What Lean would check

Ask Reglur to construct an ordinary executable function and prove one
statement about it:

> For every starting model, request and candidate outcome, the rules
> permit the candidate if and only if it equals the handler’s result.

One direction says the handler produces a permitted result. The other
says it covers every permitted result. A total Lean function supplies a
result for every input, so together these establish existence and
uniqueness. Proving only that the handler follows the rules would still
allow it to choose silently between several permitted answers.

<details>
<summary>Lean proof for the existing handwritten withdrawal handler</summary>

This proof checks the proposed criterion against `Model.pay` today.
The proof a generator would need to supply has the same statement.

```lean
import ReglurTests.Fixtures

open ReglurTests.Fixtures

theorem withdrawal_exact (before : Model) (request : Withdraw) (out : Outcome) :
    withdrawals.permits { request with balance := before.balance }
      ⟨out.returned, out.model⟩ = true ↔ out = before.pay request := by
  obtain ⟨reply, notices, ⟨balance⟩⟩ := out
  cases notices with
  | cons notice _ => cases notice
  | nil =>
    rcases before with ⟨funds⟩
    simp [withdrawals, Reglur.Rules.permits, Model.pay]
    split
    · rename_i h
      simp [h, Nat.not_le.mpr h]
    · rename_i h
      simp [h, Nat.le_of_not_gt h]
      omega
```

</details>

### A unique reply may still leave the outcome open

[`Effect`](../Reglur/Rules.lean) contains a reply and an observed view
after the action. That view might cover only part of the model. It also
omits announcements. A rule about the balance alone cannot establish
whether a failed withdrawal increments a counter or alerts the customer.

For a richer model the author must specify what else changes, what stays
fixed and what is announced. Any policy such as “keep all other fields
unchanged” must be explicit, visible in the rulebook and included in the
proof. A refusal carries no universal assumption about side effects.

## When derivation should stop

**Several outcomes fit.** In [Courses](../rulebook/Courses/Enrolment.lean),
suppose invitation 1 has already claimed seat 1. The learner asks for
seat 1 again. The three rules in `claims` exclude a successful enrolment
and preserve the seats. Both replies below satisfy them. The
[handler](../rulebook/Courses/Actions.lean) checks the invitation first.

```text
Claim seat 1 with invitation 1
  Invitation 1 already holds seat 1.
  Two permitted outcomes:
    alreadyEnrolled, seats unchanged
    seatTaken,       seats unchanged
  Which reason should the learner see?
```

If recognising the learner takes priority, specify `alreadyEnrolled` for
a used invitation and restrict `seatTaken` to a valid, unused invitation.
That resolves this overlap. Deriving the entire handler would still
require accounting for every other input and effect.

**No outcome fits.** Change the overdraft condition from `>` to `≥`.
At a balance and amount of 100, `refuseOverdraft` now demands
`insufficientFunds` and `payWithdrawal` demands `paid`. Report the input
and both requirements. Reordering them cannot repair the contradiction.

**Reglur cannot establish the answer.** A failed proof or an unsupported
expression says something about the derivation procedure. Report where
it stopped. Claim ambiguity only with distinct permitted outcomes, and
claim a conflict only when every outcome has been excluded.
[`Rules.resolve`](declarative-rules.md#when-there-are-only-a-few-possible-answers)
can help with finite choices, but its conclusions are relative to the
candidates supplied for that input.

Some choices are deliberately open. Either of two simultaneous claims
may win the last seat. Keep such requirements useful as checks over
observations. If a handwritten handler chooses a particular outcome for
model replay, identify that choice as a modelling assumption. A proof
that the choice is permitted establishes less than the equivalence above.

## A first experiment

1. State the derivation requirements in Reglur’s own rulebook. Start with
   single requests, decidable conditions, equalities and a fully observed
   model with no announcements.
2. Derive the withdrawal handler from the two named rules. Split on the
   guards, construct a result for each branch and let Lean check the
   equivalence. Keep the existing scenario and driver vocabulary unchanged.
3. Remove the balance constraint on refusal and require two example
   balances that fit. Introduce the `≥` overlap and require a conflict
   at equality. Try an unsupported expression and require an explanation
   without a claim about the consistency of the rules.
4. Run the existing checks against faulty observations: a fee on refusal
   and a short debit on payment must still fail. Then try Courses and
   reproduce the two permitted refusal reasons before revising any rules.

Keep the original propositions available for proofs, publication and
[checks against the system under test](declarative-rules.md#checking-the-system-under-test).
Derivation supplies executable model behaviour. Only observations of the
system under test can tell us how that system behaved.
