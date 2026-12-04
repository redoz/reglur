using System.Collections.Immutable;
using System.Text.Json;

namespace Vending;

/// <summary>
/// A coin-operated vending machine. Amounts are in cents.
/// <para>
/// A customer inserts coins to build up credit, then selects a slot or cancels.
/// Inserted coins go straight into the machine's coin tubes, and change and
/// refunds are paid out of those tubes. An operator restocks the slots and
/// collects the coins.
/// </para>
/// <para>A new machine is empty: no items and no coins.</para>
/// <para>Not safe to use from several threads at once.</para>
/// </summary>
public sealed class VendingMachine
{
    /// <summary>The price of one item in each slot. Slots are numbered from 0.</summary>
    public static readonly ImmutableArray<int> Prices = [35, 60, 100, 125];

    /// <summary>The most items one slot holds.</summary>
    public const int SlotCapacity = 5;

    /// <summary>The most coins of one kind the machine holds.</summary>
    public const int TubeCapacity = 10;

    public static int SlotCount => Prices.Length;

    private readonly int[] _stock = new int[SlotCount];

    /// <summary>
    /// Raised once for each thing the machine announces, in order, after the
    /// action that caused it has fully taken effect.
    /// </summary>
    public event Action<Notice>? Announced;

    /// <summary>How many items are left in each slot.</summary>
    public IReadOnlyList<int> Stock => _stock;

    /// <summary>The coins in the machine's tubes.</summary>
    public Coins Coins { get; private set; }

    /// <summary>What the customer has inserted and not yet spent or got back.</summary>
    public int Credit { get; private set; }

    /// <summary>What has been sold since the coins were last collected.</summary>
    public int Takings { get; private set; }

    /// <summary>The "exact change only" light. It is on while the machine holds no nickels.</summary>
    public bool ExactChangeOnly => Coins.Nickels == 0;

    /// <summary>Whether a slot exists and has an item left.</summary>
    public bool IsAvailable(int slot) => IsSlot(slot) && _stock[slot] > 0;

    /// <summary>Insert a coin. It is refused if the tube for that kind of coin is full.</summary>
    public Result Insert(Coin coin)
    {
        if (Coins[coin] >= TubeCapacity)
        {
            return new Refused(Refusal.TubeFull);
        }

        var lightWasOn = ExactChangeOnly;
        Coins += Coins.One(coin);
        Credit += (int)coin;

        AnnounceLight(lightWasOn);
        return new Accepted();
    }

    /// <summary>
    /// Buy one item from a slot. All of the credit is used up: whatever is left
    /// after the price comes back as change. Refused, in this order, if the slot
    /// does not exist, is sold out, costs more than the credit, or the machine
    /// cannot pay out the change.
    /// </summary>
    public Result Select(int slot)
    {
        if (!IsSlot(slot))
        {
            return new Refused(Refusal.UnknownSlot);
        }

        if (_stock[slot] == 0)
        {
            return new Refused(Refusal.SoldOut);
        }

        var price = Prices[slot];
        if (Credit < price)
        {
            return new Refused(Refusal.InsufficientCredit);
        }

        if (Coins.MakeChange(Credit - price) is not { } change)
        {
            return new Refused(Refusal.CannotMakeChange);
        }

        var lightWasOn = ExactChangeOnly;
        _stock[slot]--;
        Coins -= change;
        Credit = 0;
        Takings += price;

        Announce(new Sold(slot));
        if (_stock[slot] == 0)
        {
            Announce(new SoldOut(slot));
        }

        AnnounceLight(lightWasOn);
        return new Vended(change);
    }

    /// <summary>
    /// Give the customer's credit back. The coins need not be the ones that were
    /// inserted. With no credit, no coins come back.
    /// </summary>
    public Result Cancel()
    {
        // The inserted coins are still in the tubes, so this only fails for a
        // machine loaded from a file that was tampered with.
        if (Coins.MakeChange(Credit) is not { } refund)
        {
            return new Refused(Refusal.CannotMakeChange);
        }

        var lightWasOn = ExactChangeOnly;
        Coins -= refund;
        Credit = 0;

        AnnounceLight(lightWasOn);
        return new Refunded(refund);
    }

    /// <summary>
    /// Add items to a slot. Refused if the slot does not exist or cannot hold
    /// that many more.
    /// </summary>
    public Result Restock(int slot, int count)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(count);

        if (!IsSlot(slot))
        {
            return new Refused(Refusal.UnknownSlot);
        }

        if (count > SlotCapacity - _stock[slot])
        {
            return new Refused(Refusal.SlotFull);
        }

        _stock[slot] += count;
        return new Accepted();
    }

    /// <summary>
    /// Take every coin out of the machine and start the takings again from zero.
    /// Refused while a customer has credit.
    /// </summary>
    public Result CollectCoins()
    {
        if (Credit > 0)
        {
            return new Refused(Refusal.CustomerHasCredit);
        }

        var lightWasOn = ExactChangeOnly;
        var collected = Coins;
        Coins = Coins.None;
        Takings = 0;

        AnnounceLight(lightWasOn);
        return new Collected(collected);
    }

    /// <summary>Write the machine's state to a file, so it survives a power cut.</summary>
    public void Save(string path)
    {
        var saved = new Saved([.. _stock], Coins.Nickels, Coins.Dimes, Coins.Quarters, Credit, Takings);
        File.WriteAllText(path, JsonSerializer.Serialize(saved, SavedJson.Default.Saved));
    }

    /// <summary>Bring back a machine from a file written by <see cref="Save"/>.</summary>
    /// <exception cref="InvalidDataException">The file does not describe a possible machine.</exception>
    public static VendingMachine Load(string path)
    {
        Saved? saved;
        try
        {
            saved = JsonSerializer.Deserialize(File.ReadAllText(path), SavedJson.Default.Saved);
        }
        catch (JsonException problem)
        {
            throw new InvalidDataException($"'{path}' is not a saved vending machine.", problem);
        }

        if (saved is not { Stock: { } stock }
            || stock.Length != SlotCount
            || stock.Any(count => count is < 0 or > SlotCapacity)
            || new[] { saved.Nickels, saved.Dimes, saved.Quarters }.Any(count => count is < 0 or > TubeCapacity)
            || saved.Credit < 0
            || saved.Takings < 0)
        {
            throw new InvalidDataException($"'{path}' is not a saved vending machine.");
        }

        var machine = new VendingMachine
        {
            Coins = new Coins(saved.Nickels, saved.Dimes, saved.Quarters),
            Credit = saved.Credit,
            Takings = saved.Takings,
        };
        stock.CopyTo(machine._stock, 0);
        return machine;
    }

    private static bool IsSlot(int slot) => slot >= 0 && slot < SlotCount;

    private void Announce(Notice notice) => Announced?.Invoke(notice);

    private void AnnounceLight(bool wasOn)
    {
        if (ExactChangeOnly != wasOn)
        {
            Announce(new ExactChangeLight(ExactChangeOnly));
        }
    }
}
