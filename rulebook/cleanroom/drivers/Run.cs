namespace Reglur.Driver;

public sealed class Run(string id, string scenario)
{
    public string Id { get; } = id ?? throw new System.ArgumentNullException(nameof(id));
    public string Scenario { get; } = scenario ?? throw new System.ArgumentNullException(nameof(scenario));

    public string Name(string plain)
    {
        System.ArgumentNullException.ThrowIfNull(plain);
        return $"{plain}-{Id}";
    }

    public string Plain(string name)
    {
        System.ArgumentNullException.ThrowIfNull(name);
        return name.EndsWith("-" + Id, System.StringComparison.Ordinal)
            ? name[..^(Id.Length + 1)] : name;
    }
}
