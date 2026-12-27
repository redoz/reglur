# Bank transfers

Jane has €1.00 and John has €0.50. Jane sends John €0.30. The bank must
now show €0.70 and €0.80. Moving €0.20 would conserve money too, so checking
the total alone cannot tell us whether the bank honoured Jane's request.

## Read the rulebook

Open [Bank transfers](https://redoz.github.io/reglur/banking.html) in a browser to explore the domain,
rules, laws and scenarios without a Lean installation. The [PDF](https://redoz.github.io/reglur/banking.pdf)
includes the Lean appendix. See [how to regenerate both editions](../../docs/writing-a-rulebook.md#sharing-a-rulebook).

1. [Domain and actions](Banking/Domain.lean). Accounts are identified by
   number. A customer can own several accounts. This example uses unique
   customer names, one currency and whole euro cents. There are no fees.
   A transaction records one successful transfer. Its number starts at 1
   and increases by 1 for each payment. Each transaction debits one account
   and credits another. Refusals use no transaction number. Holds and account closures
   preserve the transaction history.
   The sender supplies a reference unique across the ledger. The first request
   creates a receipt, even on refusal. The receipt names the requested accounts,
   which may be unknown. A successful receipt matches exactly one transaction
   by reference, with the same accounts and amount. A refused receipt matches none.
   Retrying with the same accounts and
   amount returns the original response without changing the ledger. Changing
   any of those details causes a reference conflict. Use a fresh reference
   to send the same amount again or try again after a hold is released.
2. [Rules and laws](Banking/Rules.lean). `Transfers.Request.refusal` is the
   decision to review when several reasons apply. `exactAmount` describes
   the required effect on each account. An account on hold can receive
   money, but it cannot send money or close until the hold is released.
   For a retry, `replay` fixes both the response and the ledger. Lean
   [derives](../../docs/deriving-handlers.md) `Transfers.retry` from that
   rule and `Accounts.changeStatus` from the three account rules. Open
   either proof to follow its governing rules.
3. [Scenarios](Banking/Scenarios.lean). Start with `payment`. Then try
   `closedAtEitherEnd`: a closed account with no money could be refused
   for two reasons. Which should the customer hear? `fourPayments` follows
   four transfers of €2.01 through the balances and transaction history.

The conservation proof covers the **Lean model**. For the **C# bank**,
Reglur compares actual responses and observations with the model on 11 written
scenarios and 100 repeatable generated scenarios. To replay a particular
generated scenario, use `run --only 'random 0' DRIVER` with its seed.

`givenAccount` seeds a fresh account number. Funding the account is setup,
so it doesn't count as money created by a transfer. The [model](Banking/Model.lean)
defines the expected response and ledger changes for each step.
The [C# driver](csharp/Banking.Driver/Program.cs) calls a separate
[in-memory bank](csharp/Banking.Driver/Bank.cs) and reports the actual response and
whole ledger in setup order. Keep amounts and resulting balances within the
driver's signed 32-bit range; Lean's natural numbers have no such limit.

## Check it

Run `./run.ps1` here with Lean (via elan) and the .NET 11 SDK. The script
builds the book, checks the generated vocabulary, runs the scenarios and
checks the laws against the model and the C# bank. Finally it deliberately
passes €0.20 to the bank for a €0.30 request and requires the exact-amount
rule to catch it. A second check omits transactions while reporting correct
balances and requires the receipt invariant to catch the missing history.
The generated checks also exercise a one-cent error above €2 and a history
that stops recording after the third transaction.

```powershell
lake exe banking chapters
lake exe banking list
lake exe banking laws
lake exe banking laws .\csharp\Banking.Driver\bin\Debug\net11.0\Banking.Driver.exe
```

The [proofs](Banking/Proofs.lean) cover conservation, refusals and idempotence:
repeating a transfer immediately gives the same response and ledger.
[The assembled book](Banking.lean) proves conservation
for any sequence of transfers, holds, releases and closures after setup. These are claims
about the Lean handlers. The C# results cover the scenarios executed.
