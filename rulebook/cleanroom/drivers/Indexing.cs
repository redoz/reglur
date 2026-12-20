namespace Sample.Rulebook;

internal sealed class Session : Driver
{
    public static int Main() => Serve(_ => new Session());
    private Entry latest = new(new Scope.Self(), "", 0);

    protected override Entry Match(Scope @class, string type, int @event)
    {
        latest = new Entry(@class, type, @event);
        Announce(latest);
        return latest;
    }

    protected override Entry Self(bool @ref, string @params)
    {
        if (@ref) Announce(latest with { Type = @params });
        return latest;
    }

    protected override Entry Async() => latest;
}
