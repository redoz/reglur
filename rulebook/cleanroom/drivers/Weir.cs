using North.Water.Rulebook;

internal sealed class Station : Driver
{
    protected override Reading SetGate(Gate gate) => new(gate, 7);
    public static int Main() => Serve((Reglur.Driver.Run run) =>
        run.Scenario == "Flood" && Fingerprint.Length > 0
            ? new Station() : throw new System.InvalidOperationException());
}
