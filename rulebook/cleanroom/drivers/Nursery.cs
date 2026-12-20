namespace Sample.Rulebook;

internal static class Nursery
{
    internal static Canopy Copy(int index) => index switch
    {
        1 => new Canopy.Fork([], null),
        2 => new Canopy.Fork([new Canopy.Bud(), new Canopy.Bud()], new Canopy.Fork([], null)),
        _ => new Canopy.Bud()
    };
}
