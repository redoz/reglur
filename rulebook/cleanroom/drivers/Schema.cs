namespace Sample.Rulebook;

internal sealed class Session : Driver
{
    public static int Main() => Serve(_ => new Session());

    protected override @struct Return(@struct @struct)
    {
        var result = new @struct(@struct.Namespace, @struct.Use);
        Announce(result);
        return result;
    }
}
