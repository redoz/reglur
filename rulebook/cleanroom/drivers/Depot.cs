using System.Collections.Generic;
using System.Threading;

namespace Sample.Rulebook;

internal static class Program
{
    public static int Main() => Driver.Serve(_ => new Session());
}

internal sealed class Session : Driver
{
    private int stock;

    protected override int Fill(int quantity) => stock = quantity;

    protected override int Receive(int quantity, IReadOnlyList<string> labels)
    {
        Interlocked.Add(ref stock, quantity);
        foreach (var label in labels) Announce(label);
        return quantity;
    }

    protected override int CountStock() => stock;
    protected override Balance Shelf() => new(stock);
    protected override Balance Audit() => new(stock);
}
