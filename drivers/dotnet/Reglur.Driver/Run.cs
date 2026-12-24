namespace Reglur.Driver;

/// <summary>
/// One run of one scenario. The runner sends it with every start. On a system under test (SUT)
/// that other runs are using at the same time, a driver uses it to make its own calendar, users
/// and so on, with names that cannot collide with theirs.
/// </summary>
public sealed class Run
{
    public Run(string id, string scenario)
    {
        ArgumentNullException.ThrowIfNull(id);
        ArgumentNullException.ThrowIfNull(scenario);
        Id = id;
        Scenario = scenario;
    }

    /// <summary>
    /// A short text no other run shares, such as <c>k7f3q2-014</c>. It is what to search the SUT's
    /// logs for afterwards.
    /// </summary>
    public string Id { get; }

    /// <summary>The scenario's name, as shown in reports.</summary>
    public string Scenario { get; }

    /// <summary>
    /// A name no other run will use: the plain name with this run's id after it, such as
    /// <c>Jane-k7f3q2-014</c>. Give the SUT this name where the rulebook says <c>Jane</c>.
    /// </summary>
    public string Name(string plain)
    {
        ArgumentNullException.ThrowIfNull(plain);
        return $"{plain}-{Id}";
    }

    /// <summary>
    /// The plain name again: the text without this run's id after it. A text that does not end in
    /// the id is handed back unchanged.
    /// </summary>
    public string Plain(string name)
    {
        ArgumentNullException.ThrowIfNull(name);
        var ending = $"-{Id}";
        return name.EndsWith(ending, StringComparison.Ordinal) ? name[..^ending.Length] : name;
    }
}
