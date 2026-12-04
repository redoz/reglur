namespace Vending;

/// <summary>Why the machine would not do something.</summary>
public enum Refusal
{
    UnknownSlot,
    SoldOut,
    InsufficientCredit,
    CannotMakeChange,
    TubeFull,
    SlotFull,
    CustomerHasCredit,
}

/// <summary>The machine did what was asked, and hands nothing back.</summary>
public sealed record Accepted;

/// <summary>The machine handed over the product, and this change.</summary>
public sealed record Vended(Coins Change);

/// <summary>The machine handed the customer's credit back as these coins.</summary>
public sealed record Refunded(Coins Coins);

/// <summary>The machine handed all of its coins to the operator.</summary>
public sealed record Collected(Coins Coins);

/// <summary>The machine would not do it. Nothing has changed.</summary>
public sealed record Refused(Refusal Reason);

/// <summary>What the machine hands back when asked to do something.</summary>
public union Result(Accepted, Vended, Refunded, Collected, Refused);
