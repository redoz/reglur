using Banking;
using Banking.Driver.Rulebook;
using View = Banking.Driver.Rulebook;

return Driver.Serve(_ => new BankDriver(args.Contains("--short-transfer"), args.Contains("--omit-history"),
    args.Contains("--pay-twice")));

internal sealed class BankDriver(bool shortTransfer, bool omitHistory, bool payTwice) : Driver
{
    private readonly Bank _bank = new();

    protected override Response GivenAccount(int accountNumber, string owner, int balance)
    {
        _bank.Seed(new(accountNumber, owner, balance));
        return Response.Ready;
    }

    protected override Response Transfer(int source, int destination, int amount, int reference)
    {
        // Negative control: move €0.20 for a €0.30 request. Both sides still agree on the total.
        if (shortTransfer && amount == 30) amount = 20;
        if (payTwice && _bank.Receipts.Any(r => r.Reference == reference))
            reference = _bank.Receipts.Max(r => r.Reference) + 1;
        return Report(_bank.Transfer(source, destination, amount, reference), Response.Transferred);
    }

    protected override Response PlaceHold(int accountNumber) => Report(_bank.SetHold(accountNumber, true), Response.HoldPlaced);
    protected override Response ReleaseHold(int accountNumber) => Report(_bank.SetHold(accountNumber, false), Response.HoldReleased);
    protected override Response CloseAccount(int accountNumber) => Report(_bank.Close(accountNumber), Response.Closed);

    protected override View.Ledger Ledger() => new(
        [.. _bank.Accounts.Select(a => a.Owner).Distinct().Select(name => new Customer(name))],
        [.. _bank.Accounts.Select(a => new View.Account(a.Number, a.Owner, a.Cents,
            a.State switch
            {
                AccountState.Active => Status.Active,
                AccountState.Hold => Status.Hold,
                AccountState.Closed => Status.Closed,
                _ => throw new ArgumentOutOfRangeException(nameof(a.State))
            }))],
        omitHistory ? [] : [.. _bank.Transactions.Select(t =>
            new View.Transaction(t.Number, t.Source, t.Destination, t.Cents, t.Reference))],
        [.. _bank.Receipts.Select(r => new View.Receipt(r.Reference, r.Source, r.Destination,
            r.Cents, Report(r.Failure, Response.Transferred)))]);

    private static Response Report(Failure? failure, Response success) => failure switch
    {
        null => success,
        Failure.Unknown => Response.UnknownAccount,
        Failure.SameAccount => Response.SameAccount,
        Failure.Zero => Response.ZeroAmount,
        Failure.Closed => Response.AccountClosed,
        Failure.OnHold => Response.AccountOnHold,
        Failure.NotOnHold => Response.NotOnHold,
        Failure.ShortOfFunds => Response.InsufficientFunds,
        Failure.NotEmpty => Response.BalanceRemaining,
        Failure.ReferenceConflict => Response.ReferenceConflict,
        _ => throw new ArgumentOutOfRangeException(nameof(failure))
    };
}
