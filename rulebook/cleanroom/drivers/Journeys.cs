namespace Sample.Rulebook;

internal static class Journeys
{
    internal static RouteOfString Copy(RouteOfString route) => route switch
    {
        RouteOfString.Finish => new RouteOfString.Finish(),
        RouteOfString.Pause(var rest) => new RouteOfString.Pause(Copy(rest)),
        RouteOfString.Travel(LegOfString.Via(var port, var next)) =>
            new RouteOfString.Travel(new LegOfString.Via(port, Copy(next)))
    };
}
