"""First reading of readable, observationOrder and places in the 340-entry edition."""

# Guess a protected method like Announce, and distinguish runner filtering
# from reporting on the wire. Assume each step collects its own distinct hits.
caller = """namespace Sample.Rulebook;
internal sealed class Warehouse : Driver
{
    public static int Main() => Driver.Serve(_ => new Warehouse());
    protected override int Fill(int quantity) { Reach("setup"); return quantity; }
    protected override int Receive(int quantity, System.Collections.Generic.IReadOnlyList<string> labels)
    {
        foreach (var label in labels) Reach(label);
        return quantity;
    }
    protected override int CountStock() => 0;
    protected override Balance Shelf() => new(0);
    protected override Balance Audit() => new(0);
}
"""

predictions = {
    "fixture": ["setup"], "duplicates": ["z", "a"], "same next step": ["z"],
    "no hits": None, "after restart": ["z"], "group": ["z", "a"],
}
