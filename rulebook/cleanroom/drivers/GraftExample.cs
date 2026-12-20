namespace Sample.Rulebook;

internal static class GraftExample
{
    internal static Plant Copy(Plant item) => item switch
    {
        Plant.Seed => new Plant.Seed(),
        Plant.Cutting(var parent, var year) => new Plant.Cutting(
            new Graft(parent.Origin is null ? null : Copy(parent.Origin), parent.Nearby), year)
    };
}
