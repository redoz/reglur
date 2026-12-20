using Sample.Rulebook;

return Driver.Serve(_ => new Scanner());

sealed class Scanner : Driver
{
    private int scanned;

    protected override int LoadBatch(int size) => scanned = size;
    protected override int Scan2DLabel() => scanned++;
    protected override int ReadHTTPCode(string parcelID, bool useCache)
    {
        if (!useCache) Announce(parcelID);
        return scanned;
    }

    protected override Reading Rack2View() => new(scanned);
}
