using System.Threading;

public sealed class Silo
{
    private int units;

    public Silo() => units = 0;
    public int Fill(int quantity) => units = quantity;

    public int Receive(int quantity)
    {
        if (quantity == 0) return 0;
        Interlocked.Add(ref units, quantity);
        return quantity;
    }

    public int Count() => units;
    public int Shelf() => units;
    public int Audit() => units;
}
