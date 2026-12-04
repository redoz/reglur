namespace Vending.Driver;

/// <summary>
/// Carries out the rulebook's actions on a real <see cref="VendingMachine"/> and reports what the
/// rulebook's observers see. Types written <c>Rulebook.X</c> are the rulebook's, generated from
/// its vocabulary; the others are the machine's own.
/// </summary>
internal sealed class MachineDriver : Rulebook.Driver
{
    private readonly VendingMachine _machine = new();

    public MachineDriver() => _machine.Announced += notice => Announce(ToRulebook(notice));

    protected override Rulebook.Returned Insert(Rulebook.Coin coin) => ToRulebook(_machine.Insert(ToMachine(coin)));

    protected override Rulebook.Returned Select(int slot) => ToRulebook(_machine.Select(slot));

    protected override Rulebook.Returned Cancel() => ToRulebook(_machine.Cancel());

    protected override Rulebook.Returned Restock(int slot, int count) => ToRulebook(_machine.Restock(slot, count));

    protected override Rulebook.Returned CollectCoins() => ToRulebook(_machine.CollectCoins());

    protected override Rulebook.Display Display() => DisplayOf(_machine);

    protected override Rulebook.ServicePanel ServicePanel() => ServicePanelOf(_machine);

    /// <summary>Saves the machine, starts a second one from the file, and reports what that one shows.</summary>
    protected override Rulebook.Everything AfterPowerCut()
    {
        var file = Path.Combine(Path.GetTempPath(), $"vending-{Guid.NewGuid():N}.json");
        try
        {
            _machine.Save(file);
            var restarted = VendingMachine.Load(file);
            return new(DisplayOf(restarted), ServicePanelOf(restarted));
        }
        finally
        {
            File.Delete(file);
        }
    }

    private static Rulebook.Display DisplayOf(VendingMachine machine) =>
        new(machine.Credit, [.. machine.Stock.Select((_, slot) => machine.IsAvailable(slot))], machine.ExactChangeOnly);

    private static Rulebook.ServicePanel ServicePanelOf(VendingMachine machine) =>
        new([.. machine.Stock], ToRulebook(machine.Coins), machine.Takings);

    private static Rulebook.Returned ToRulebook(Result result) => result switch
    {
        Accepted => new Rulebook.Returned.Accepted(),
        Vended vended => new Rulebook.Returned.Vended(ToRulebook(vended.Change)),
        Refunded refunded => new Rulebook.Returned.Refunded(ToRulebook(refunded.Coins)),
        Collected collected => new Rulebook.Returned.Collected(ToRulebook(collected.Coins)),
        Refused refused => new Rulebook.Returned.Refused(ToRulebook(refused.Reason)),
    };

    private static Rulebook.Notice ToRulebook(Notice notice) => notice switch
    {
        Sold sold => new Rulebook.Notice.Sold(sold.Slot),
        SoldOut soldOut => new Rulebook.Notice.SoldOut(soldOut.Slot),
        ExactChangeLight light => new Rulebook.Notice.ExactChangeLight(light.On),
    };

    private static Rulebook.Coins ToRulebook(Coins coins) => new(coins.Nickels, coins.Dimes, coins.Quarters);

    private static Rulebook.Refusal ToRulebook(Refusal reason) => reason switch
    {
        Refusal.UnknownSlot => Rulebook.Refusal.UnknownSlot,
        Refusal.SoldOut => Rulebook.Refusal.SoldOut,
        Refusal.InsufficientCredit => Rulebook.Refusal.InsufficientCredit,
        Refusal.CannotMakeChange => Rulebook.Refusal.CannotMakeChange,
        Refusal.TubeFull => Rulebook.Refusal.TubeFull,
        Refusal.SlotFull => Rulebook.Refusal.SlotFull,
        Refusal.CustomerHasCredit => Rulebook.Refusal.CustomerHasCredit,
        _ => throw new InvalidOperationException($"The rulebook has no refusal '{reason}'."),
    };

    private static Coin ToMachine(Rulebook.Coin coin) => coin switch
    {
        Rulebook.Coin.Nickel => Coin.Nickel,
        Rulebook.Coin.Dime => Coin.Dime,
        Rulebook.Coin.Quarter => Coin.Quarter,
        _ => throw new InvalidOperationException($"The machine has no coin '{coin}'."),
    };
}
