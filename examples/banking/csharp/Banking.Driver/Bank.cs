namespace Banking;

internal enum Failure { Unknown, SameAccount, Zero, Closed, OnHold, NotOnHold, ShortOfFunds, NotEmpty, ReferenceConflict }
internal enum AccountState { Active, Hold, Closed }
internal sealed record Transaction(int Number, int Source, int Destination, int Cents, int Reference);
internal sealed record Receipt(int Reference, int Source, int Destination, int Cents, Failure? Failure);

internal sealed class Account(int number, string owner, int cents)
{
    public int Number { get; } = number;
    public string Owner { get; } = owner;
    public int Cents { get; set; } = cents;
    public AccountState State { get; set; } = AccountState.Active;
}

// A single-session in-memory bank. No dependency on the rulebook or its driver.
internal sealed class Bank
{
    private readonly Dictionary<int, Account> _accounts = [];
    private readonly List<Transaction> _transactions = [];
    private readonly Dictionary<int, Receipt> _receipts = [];

    public IEnumerable<Account> Accounts => _accounts.Values;
    public IEnumerable<Transaction> Transactions => _transactions;
    public IEnumerable<Receipt> Receipts => _receipts.Values.Reverse();

    public void Seed(Account account) => _accounts.Add(account.Number, account);

    public Failure? Transfer(int from, int to, int cents, int reference)
    {
        if (_receipts.TryGetValue(reference, out var original))
            return (from, to, cents) == (original.Source, original.Destination, original.Cents)
                ? original.Failure : Failure.ReferenceConflict;

        var failure = Pay(from, to, cents, reference);
        _receipts.Add(reference, new(reference, from, to, cents, failure));
        return failure;
    }

    private Failure? Pay(int from, int to, int cents, int reference)
    {
        if (!_accounts.TryGetValue(from, out var payer) || !_accounts.TryGetValue(to, out var payee))
            return Failure.Unknown;
        if (payer == payee) return Failure.SameAccount;
        if (cents == 0) return Failure.Zero;
        if (payer.State == AccountState.Closed || payee.State == AccountState.Closed) return Failure.Closed;
        if (payer.State == AccountState.Hold) return Failure.OnHold;
        if (payer.Cents < cents) return Failure.ShortOfFunds;

        payee.Cents = checked(payee.Cents + cents);
        payer.Cents -= cents;
        _transactions.Add(new(_transactions.Count + 1, from, to, cents, reference));
        return null;
    }

    public Failure? SetHold(int number, bool hold)
    {
        if (!_accounts.TryGetValue(number, out var account)) return Failure.Unknown;
        if (account.State == AccountState.Closed) return Failure.Closed;
        if ((account.State == AccountState.Hold) == hold) return hold ? Failure.OnHold : Failure.NotOnHold;
        account.State = hold ? AccountState.Hold : AccountState.Active;
        return null;
    }

    public Failure? Close(int number)
    {
        if (!_accounts.TryGetValue(number, out var account)) return Failure.Unknown;
        if (account.State == AccountState.Closed) return Failure.Closed;
        if (account.State == AccountState.Hold) return Failure.OnHold;
        if (account.Cents != 0) return Failure.NotEmpty;
        account.State = AccountState.Closed;
        return null;
    }
}
