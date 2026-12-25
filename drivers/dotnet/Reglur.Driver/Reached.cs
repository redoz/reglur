using System.Collections.Concurrent;
using System.Diagnostics.CodeAnalysis;
using System.Reflection;
using System.Text.Json.Nodes;

namespace Reglur.Driver;

/// <summary>
/// The places in the code of the system under test (SUT) that have been executed for the first
/// time since they were last asked for.
/// <para>
/// An assembly knows this only if it was built with probes (<c>-p:ReglurProbes=true</c>, see
/// <c>Reglur.Probes.targets</c>). The C# compiler then makes every method keep an array of flags,
/// one for each statement, and set a flag when its statement runs. Such an assembly carries two
/// things. One is the class <c>Microsoft.CodeAnalysis.Runtime.Instrumentation</c>, compiled into
/// it from <c>Instrumentation.g.cs</c>, which hands the arrays out and keeps a record of them. The
/// other is a resource that says which stretch of source each flag stands for; <see cref="ProbeMap"/>
/// reads it. This class finds such assemblies, those loaded already and those loaded later, and
/// looks through their flags. With no such assembly there is nothing to look through, and asking
/// costs next to nothing.
/// </para>
/// <para>
/// A place is where a statement starts. It is reported once, however many flags stand for it and
/// whichever assembly it is in. Places in generated source, in files whose names end in
/// <c>.g.cs</c>, are not reported.
/// </para>
/// <para>Not safe to ask from several threads at once. The host asks between steps, from its one thread.</para>
/// </summary>
internal sealed class Reached : IDisposable
{
    private const string HelperClass = "Microsoft.CodeAnalysis.Runtime.Instrumentation";
    private const string PayloadsField = "Payloads";
    private const string ChangesField = "Changes";

    /// <summary>How many methods one of the lists in <c>Payloads</c> holds, as a number of bits.</summary>
    private const int ListBits = 12;

    private readonly Func<Assembly, bool>? _only;
    private readonly ProbeReports? _reports;

    /// <summary>Assemblies that have been loaded and not yet looked at. Filled from whichever thread loads one.</summary>
    private readonly ConcurrentQueue<Assembly> _unseen = new();

    private readonly List<Probed> _probed = [];

    /// <summary>Every place reported so far.</summary>
    private readonly HashSet<string> _reported = new(StringComparer.Ordinal);

    /// <summary>One assembly that was built with probes.</summary>
    private sealed class Probed(bool[]?[]?[] payloads, int[] changes, ProbeMap spans)
    {
        /// <summary>The flags of each method that has run, by the method's number. The assembly adds to it.</summary>
        public bool[]?[]?[] Payloads { get; } = payloads;

        /// <summary>Its one entry goes up whenever <see cref="Payloads"/> gets an entry.</summary>
        public int[] Changes { get; } = changes;

        public ProbeMap Spans { get; } = spans;

        /// <summary>What <see cref="Changes"/> said when <see cref="Payloads"/> was last looked through.</summary>
        public int Seen { get; set; }

        /// <summary>Which methods' flags have been found, by the method's number.</summary>
        public bool[] Found { get; } = new bool[spans.Methods + 1];

        /// <summary>The methods that still have a place to report.</summary>
        public List<Watched> Watching { get; } = [];
    }

    /// <summary>
    /// One method's flags, and the place each stands for. A place is taken out once its flag has
    /// been seen set, and is absent from the start if it is not one to report.
    /// </summary>
    private sealed class Watched(bool[] flags, string?[] places, int left)
    {
        public bool[] Flags { get; } = flags;

        public string?[] Places { get; } = places;

        /// <summary>How many places are left.</summary>
        public int Left { get; set; } = left;
    }

    /// <param name="only">Which assemblies to look at. All of them, if nothing is given. For tests.</param>
    /// <param name="reports">Completed child reports for this conversation, when collecting an inventory.</param>
    public Reached(Func<Assembly, bool>? only = null, ProbeReports? reports = null)
    {
        _only = only;
        _reports = reports;

        // Listening starts before the look at what is loaded already, so that no assembly falls
        // between the two. One that is caught by both is recognised when it is looked at.
        AppDomain.CurrentDomain.AssemblyLoad += Loaded;
        foreach (var assembly in AppDomain.CurrentDomain.GetAssemblies())
        {
            _unseen.Enqueue(assembly);
        }
    }

    /// <summary>How many methods are still looked at when asked: those that have run and have a place left to report. For tests.</summary>
    internal int Watching => _probed.Sum(probed => probed.Watching.Count);

    public void Dispose() => AppDomain.CurrentDomain.AssemblyLoad -= Loaded;

    /// <summary>
    /// The places first reached since this was last asked, each as <c>project:path:line:column</c>,
    /// or nothing if there are none.
    /// </summary>
    public JsonArray? Drain()
    {
        DiscoverAssemblies();
        JsonArray? reached = null;
        for (var index = 0; index < _probed.Count; index++)
        {
            var probed = _probed[index];

            // A method has no flags until it first runs. The count is read before the flags are
            // looked for, so that flags added meanwhile are looked for again the next time.
            var changes = Volatile.Read(ref probed.Changes[0]);
            if (changes != probed.Seen)
            {
                Find(probed);
                probed.Seen = changes;
            }

            // A method whose places have all been reported is not looked at again.
            var watching = probed.Watching;
            for (var at = watching.Count - 1; at >= 0; at--)
            {
                var watched = watching[at];
                var flags = watched.Flags;
                var places = watched.Places;
                for (var flag = 0; flag < flags.Length; flag++)
                {
                    // The method sets a flag without telling other threads at once. A flag that is
                    // missed here is seen the next time.
                    if (flags[flag] && places[flag] is { } place)
                    {
                        places[flag] = null;
                        watched.Left--;
                        Report(place, ref reached);
                    }
                }

                if (watched.Left == 0)
                {
                    watching[at] = watching[^1];
                    watching.RemoveAt(watching.Count - 1);
                }
            }
        }

        if (_reports is not null)
        {
            foreach (var place in _reports.Collect()) Report(place, ref reached);
        }

        return reached;
    }

    private void Report(string place, ref JsonArray? reached)
    {
        if (!_reported.Add(place)) return;
        reached ??= [];
        reached.Add((JsonNode)JsonValue.Create(place));
    }

    public bool WasReached(string place) => _reported.Contains(place);

    public IEnumerable<string> Inventory()
    {
        DiscoverAssemblies();
        foreach (var probed in _probed)
        {
            for (var row = 0; row < probed.Spans.Methods; row++)
            {
                foreach (var span in Described(probed.Spans, row))
                {
                    if (!span.Generated) yield return span.Place;
                }
            }
        }
    }

    private void DiscoverAssemblies()
    {
        while (_unseen.TryDequeue(out var assembly)) Look(assembly);
    }

    private void Loaded(object? sender, AssemblyLoadEventArgs loaded) => _unseen.Enqueue(loaded.LoadedAssembly);

    /// <summary>Starts watching the methods of an assembly that have run for the first time.</summary>
    private static void Find(Probed probed)
    {
        var lists = probed.Payloads;
        for (var high = 0; high < lists.Length; high++)
        {
            if (Volatile.Read(ref lists[high]) is not { } list)
            {
                continue;
            }

            for (var low = 0; low < list.Length; low++)
            {
                var method = (high << ListBits) | low;
                if (Volatile.Read(ref list[low]) is not { } flags || method >= probed.Found.Length || probed.Found[method])
                {
                    continue;
                }

                probed.Found[method] = true;
                var places = Places(probed.Spans, method, flags.Length);
                var left = places.Count(place => place is not null);
                if (left > 0)
                {
                    probed.Watching.Add(new(flags, places, left));
                }
            }
        }
    }

    private static SourceRange[] Described(ProbeMap spans, int row)
    {
        try
        {
            return spans.Of(row);
        }
        catch (InvalidDataException)
        {
            return [];
        }
    }

    /// <summary>
    /// The place each flag of a method stands for, or nothing for a flag that is not reported:
    /// one in generated source, or one the assembly does not describe.
    /// </summary>
    private static string?[] Places(ProbeMap spans, int method, int flags)
    {
        var places = new string?[flags];
        // A method's number counts from 1, and the rows from 0.
        var described = method >= 1 ? Described(spans, method - 1) : [];
        for (var flag = 0; flag < Math.Min(flags, described.Length); flag++)
        {
            if (!described[flag].Generated)
            {
                places[flag] = described[flag].Place;
            }
        }

        return places;
    }

    private void Look(Assembly assembly)
    {
        if (_only is { } only && !only(assembly))
        {
            return;
        }

        try
        {
            if (assembly.IsDynamic
                || Record(assembly) is not (var payloads, var changes)
                || _probed.Exists(probed => ReferenceEquals(probed.Payloads, payloads))
                || ProbeMap.Read(assembly) is not { } spans)
            {
                return;
            }

            _probed.Add(new(payloads, changes, spans));
        }
        catch (Exception problem) when (problem is not OutOfMemoryException)
        {
            // An assembly that cannot be looked into is one whose places are not reported.
        }
    }

    /// <summary>
    /// The record an assembly built with probes keeps of the flags it has handed out, or nothing
    /// if the assembly was not built so. <c>Instrumentation.g.cs</c> describes the two fields.
    /// </summary>
    [UnconditionalSuppressMessage(
        "Trimming",
        "IL2026:RequiresUnreferencedCode",
        Justification = "The class is looked for by name. If it has been trimmed away, or was never there, no places are reported.")]
    [UnconditionalSuppressMessage(
        "Trimming",
        "IL2075:DynamicallyAccessedMembers",
        Justification = "The fields are looked for by name. If they have been trimmed away, no places are reported.")]
    private static (bool[]?[]?[] Payloads, int[] Changes)? Record(Assembly assembly)
    {
        const BindingFlags Any = BindingFlags.Static | BindingFlags.Public | BindingFlags.NonPublic;

        // Reading a field runs the class's initialiser, which makes both.
        var helper = assembly.GetType(HelperClass, throwOnError: false);
        return helper?.GetField(PayloadsField, Any)?.GetValue(null) is bool[]?[]?[] payloads
            && helper.GetField(ChangesField, Any)?.GetValue(null) is int[] { Length: > 0 } changes
            ? (payloads, changes)
            : null;
    }
}
