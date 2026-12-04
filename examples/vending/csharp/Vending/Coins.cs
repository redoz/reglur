namespace Vending;

/// <summary>A coin the machine accepts. The number is what it is worth, in cents.</summary>
public enum Coin
{
    Nickel = 5,
    Dime = 10,
    Quarter = 25,
}

/// <summary>A handful of coins: how many of each kind.</summary>
public readonly record struct Coins(int Nickels, int Dimes, int Quarters)
{
    public static Coins None => default;

    public static Coins One(Coin coin) => coin switch
    {
        Coin.Nickel => new(1, 0, 0),
        Coin.Dime => new(0, 1, 0),
        Coin.Quarter => new(0, 0, 1),
        _ => throw new ArgumentOutOfRangeException(nameof(coin), coin, "Not a coin the machine accepts."),
    };

    /// <summary>What the coins are worth together, in cents.</summary>
    public int Value =>
        Nickels * (int)Coin.Nickel + Dimes * (int)Coin.Dime + Quarters * (int)Coin.Quarter;

    /// <summary>How many there are of one kind.</summary>
    public int this[Coin coin] => coin switch
    {
        Coin.Nickel => Nickels,
        Coin.Dime => Dimes,
        Coin.Quarter => Quarters,
        _ => throw new ArgumentOutOfRangeException(nameof(coin), coin, "Not a coin the machine accepts."),
    };

    public static Coins operator +(Coins a, Coins b) =>
        new(a.Nickels + b.Nickels, a.Dimes + b.Dimes, a.Quarters + b.Quarters);

    public static Coins operator -(Coins a, Coins b) =>
        new(a.Nickels - b.Nickels, a.Dimes - b.Dimes, a.Quarters - b.Quarters);

    /// <summary>
    /// The coins to pay out for <paramref name="amount"/> cents, taken from these:
    /// as many quarters as possible, then as many dimes as possible, as long as
    /// the rest can still be paid. Null when no combination adds up.
    /// </summary>
    public Coins? MakeChange(int amount)
    {
        if (amount < 0 || amount % (int)Coin.Nickel != 0)
        {
            return null;
        }

        // Taking the largest coins first without ever going back is not enough:
        // 30 cents from one quarter and three dimes is three dimes.
        for (var quarters = Math.Min(Quarters, amount / (int)Coin.Quarter); quarters >= 0; quarters--)
        {
            var afterQuarters = amount - quarters * (int)Coin.Quarter;
            for (var dimes = Math.Min(Dimes, afterQuarters / (int)Coin.Dime); dimes >= 0; dimes--)
            {
                var nickels = (afterQuarters - dimes * (int)Coin.Dime) / (int)Coin.Nickel;
                if (nickels <= Nickels)
                {
                    return new Coins(nickels, dimes, quarters);
                }
            }
        }

        return null;
    }
}
