namespace Reglur.Driver;

public sealed record Run(string Id, string Scenario)
{
    public string Name(string plain) => $"{plain}-{Id}";
    public string Plain(string name) => name.EndsWith("-" + Id, System.StringComparison.Ordinal)
        ? name[..^(Id.Length + 1)] : name;
}
