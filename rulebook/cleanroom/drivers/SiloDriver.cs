using System.Collections.Generic;

namespace Sample.Rulebook;

internal sealed class Warehouse : Driver
{
    public static int Main() => Driver.Serve(_ => new Warehouse());
    private readonly Silo silo = new();

    protected override int Fill(int quantity) => silo.Fill(quantity);
    protected override int Receive(int quantity, IReadOnlyList<string> labels)
    {
        foreach (var label in labels) Announce(label);
        return silo.Receive(quantity);
    }
    protected override int CountStock() => silo.Count();
    protected override Balance Shelf() => new(silo.Shelf());
    protected override Balance Audit() => new(silo.Audit());
}
