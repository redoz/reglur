using System.Collections.Generic;
using Reglur.Driver;

namespace Sample.Rulebook;

internal sealed class Harbour(Run run) : Driver
{
    private readonly HashSet<string> issued = [];
    private readonly Dictionary<string, string> latest = [];

    public static int Main() => Serve(run => new Harbour(run));

    protected override string Issue(string owner)
    {
        var berth = issued.Count == 0 ? "?berth-7" : run.Name($"B{issued.Count + 1}");
        issued.Add(berth);
        latest[owner] = berth;
        Announce(owner);
        return berth;
    }

    protected override string? Locate(string berth) => issued.Contains(berth) ? berth : null;
    protected override string? Lookup(string owner) => latest.GetValueOrDefault(owner);
}
