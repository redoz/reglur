namespace Reglur.Driver;

/// <summary>One conversation's inventory and completed child reports, independent of the wire protocol.</summary>
internal sealed class ProbeReports : IDisposable
{
    internal const string DirectoryVariable = "REGLUR_PROBE_REPORTS";
    private readonly string? _previous = Environment.GetEnvironmentVariable(DirectoryVariable);
    private readonly DirectoryInfo _directory = Directory.CreateTempSubdirectory("reglur-probes-");
    private readonly HashSet<string> _inventory = new(StringComparer.Ordinal);

    public ProbeReports() => Environment.SetEnvironmentVariable(DirectoryVariable, _directory.FullName);

    public void Dispose()
    {
        Environment.SetEnvironmentVariable(DirectoryVariable, _previous);
        _directory.Delete(recursive: true);
    }

    public void WriteInventory(string path, Reached reached)
    {
        foreach (var (place, _) in ReadReports()) _inventory.Add(place);
        _inventory.UnionWith(reached.Inventory());
        File.WriteAllLines(path, _inventory.Order(StringComparer.Ordinal));
    }

    public IEnumerable<string> Collect()
    {
        foreach (var (place, hit) in ReadReports())
        {
            _inventory.Add(place);
            if (hit) yield return place;
        }
    }

    private IEnumerable<(string Place, bool Hit)> ReadReports()
    {
        foreach (var file in _directory.EnumerateFiles("*.complete"))
        {
            foreach (var line in File.ReadLines(file.FullName))
            {
                if (line.Length < 2 || line[0] is not ('+' or '-'))
                {
                    throw new InvalidDataException("Invalid child probe report.");
                }

                yield return (line[1..], line[0] == '+');
            }

            file.Delete();
        }
    }

    internal sealed class Child(string directory) : IDisposable
    {
        private readonly Reached _reached = new();

        public void Dispose()
        {
            using var reached = _reached;
            var path = Path.Combine(directory, Path.GetRandomFileName());
            reached.Drain();
            File.WriteAllLines(path, reached.Inventory().Distinct(StringComparer.Ordinal)
                .Select(place => (reached.WasReached(place) ? "+" : "-") + place));
            File.Move(path, path + ".complete");
        }
    }
}
