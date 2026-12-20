namespace Sample.Rulebook;

internal static class Routes
{
    internal static PlanOfNatOptionOfString Copy(PlanOfNatOptionOfString plan) =>
        new(Copy(plan.Outward), Copy(plan.Home), Copy(plan.Alternative));

    private static PathOfNat Copy(PathOfNat leg) => leg switch
    {
        PathOfNat.Stop => new PathOfNat.Stop(),
        PathOfNat.Via(var point, var rest) => new PathOfNat.Via(point, Copy(rest))
    };

    private static PathOfOptionOfString Copy(PathOfOptionOfString leg) => leg switch
    {
        PathOfOptionOfString.Stop => new PathOfOptionOfString.Stop(),
        PathOfOptionOfString.Via(var point, var rest) => new PathOfOptionOfString.Via(point, Copy(rest))
    };
}
