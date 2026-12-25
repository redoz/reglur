using System.Diagnostics;
using System.Reflection;
using System.Text;
using System.Text.Json.Nodes;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.Emit;
using Microsoft.CodeAnalysis.Text;
using Xunit;

namespace Reglur.Driver.Tests;

/// <summary>
/// Probes: what the C# compiler's own instrumentation notes about the code of a system under test
/// (SUT), how that is read, and what the host then tells the runner. A small assembly is compiled
/// here as a build with probes compiles a SUT: with the instrumentation switched on and with
/// <c>Instrumentation.g.cs</c> in it. It is then loaded and run.
/// </summary>
public sealed class ProbesTests
{
    /// <summary>
    /// The code that is instrumented. The tests name a place in it by a piece of its text, so the
    /// pieces they use must each be there only once.
    /// </summary>
    private const string Source = """
        using System;
        using System.Collections.Generic;
        using System.Linq;
        using System.Threading.Tasks;

        namespace Sample;

        public static class Code
        {
            public static string Branch(int n)
            {
                if (n > 0)
                {
                    return "positive";
                }

                return "not positive";
            }

            public static int Loop(int n)
            {
                var sum = 0;
                for (var i = 0; i < n; i++)
                {
                    sum += i;
                }

                return sum;
            }

            public static string Guard(string text)
            {
                var log = "";
                try
                {
                    log += "try;";
                    log += int.Parse(text);
                }
                catch (FormatException)
                {
                    log += "catch;";
                }
                finally
                {
                    log += "finally";
                }

                return log;
            }

            public static string Switch(int n)
            {
                switch (n)
                {
                    case 0: return "zero";
                    case 1: return "one";
                    case 2: return "two";
                    case 3: return "three";
                    default: return "many";
                }
            }

            public static int Lambda(IEnumerable<int> numbers) => numbers.Where(n => n % 2 == 0).Sum(n => n * 10);

            public static async Task<int> Async(int n)
            {
                await Task.Yield();
                var doubled = n * 2;
                await Task.Delay(1);
                return doubled + 1;
            }

            public static IEnumerable<int> Iterator(int n)
            {
                for (var j = 0; j < n; j++)
                {
                    yield return j * j;
                }
            }

            public static string Choose(int n) => n > 5 ? "big" : "small";

            public static void Fail(string why)
            {
                throw new InvalidOperationException(why);
            }

            public static int Generated(int n) => Made.Up(n);
        }

        public sealed class Counter
        {
            private int _count = 1234;

            public Counter() { }

            public Counter(int start) { _count = start; }

            public int Next() => ++_count;

            public int Kept { get; set; }
        }

        public partial class Split
        {
            private int _a = 11;

            public int First() => _a + _b;
        }
        """;

    /// <summary>The other half of a class, in a file of its own.</summary>
    private const string SecondSource = """
        namespace Sample;

        public partial class Split
        {
            private int _b = 22;

            public int Second() => _b;
        }
        """;

    /// <summary>Code as a source generator writes it: in a file whose name ends in <c>.g.cs</c>.</summary>
    private const string MadeSource = """
        namespace Sample;

        public static class Made
        {
            public static int Up(int n)
            {
                return n + 1;
            }
        }
        """;

    private const string File = "Sample.cs";
    private const string SecondFile = "Second.cs";
    private const string MadeFile = "Made.g.cs";

    /// <summary>The paths are ones from another machine, as they are for a SUT that was built elsewhere.</summary>
    private static readonly (string Path, string Text)[] Sources =
    [
        ("/home/builder/sample/src/" + File, Source),
        ("/home/builder/sample/src/" + SecondFile, SecondSource),
        ("/home/builder/sample/obj/generated/" + MadeFile, MadeSource),
    ];

    private static int _built;

    [Theory]
    [InlineData(OptimizationLevel.Debug)]
    [InlineData(OptimizationLevel.Release)]
    public void An_assembly_with_probes_does_what_it_does_without(OptimizationLevel optimization)
    {
        var plain = Compile(probes: false, optimization);
        var probed = Compile(probes: true, optimization);

        Assert.Null(ProbeMap.Read(plain));
        Assert.NotNull(ProbeMap.Read(probed));
        Assert.Equal(Results(plain), Results(probed));

        // And it has noted every place while doing it, optimised or not.
        using var reached = new Reached(only: one => one == probed);
        Assert.True(Drained(reached).Count > 40);
    }

    [Fact]
    public void Every_flag_stands_for_the_stretch_of_source_it_was_made_for()
    {
        var assembly = Compile();
        var spans = ProbeMap.Read(assembly)!;
        Exactly(spans.Files.Where(file => !file.EndsWith("Instrumentation.g.cs", StringComparison.Ordinal)), File, SecondFile, MadeFile);

        // A method's first flag is for the method as a whole, and the others for its statements.
        // The condition of an "if" has one. The condition of a "for" has none.
        Assert.Equal(
            [
                Stretch("if (n > 0)") with { Line = Stretch("public static string Branch").Line, Column = 5, EndLine = Stretch("return \"not positive\";").Line + 1, EndColumn = 6 },
                Stretch("return \"positive\";"),
                Stretch("n > 0"),
                Stretch("return \"not positive\";"),
            ],
            Of(assembly, spans, "Code", "Branch"));
        Assert.Equal(
            [Stretch("var sum = 0;"), Stretch("i = 0"), Stretch("i++"), Stretch("sum += i;"), Stretch("return sum;")],
            Of(assembly, spans, "Code", "Loop")[1..]);
        Assert.Equal(
            [
                Stretch("var log = \"\";"),
                Stretch("log += \"try;\";"),
                Stretch("log += int.Parse(text);"),
                Stretch("log += \"catch;\";"),
                Stretch("log += \"finally\";"),
                Stretch("return log;"),
            ],
            Of(assembly, spans, "Code", "Guard")[1..]);

        // A switch has one for what it switches on, which comes after those of its cases.
        Assert.Equal(
            [
                Stretch("return \"zero\";"),
                Stretch("return \"one\";"),
                Stretch("return \"two\";"),
                Stretch("return \"three\";"),
                Stretch("return \"many\";"),
                Stretch("switch (n)") with { Column = Stretch("switch (n)").Column + 8, EndColumn = Stretch("switch (n)").Column + 9 },
            ],
            Of(assembly, spans, "Code", "Switch")[1..]);

        // Lambdas, and the hidden classes behind async methods and iterators, have no flags of
        // their own. What is in them belongs to the method they were written in.
        Assert.Equal(
            [
                Stretch("public static int Lambda(IEnumerable<int> numbers) => numbers.Where(n => n % 2 == 0).Sum(n => n * 10);"),
                Stretch("n % 2 == 0"),
                Stretch("n * 10"),
                Stretch("numbers.Where(n => n % 2 == 0).Sum(n => n * 10)"),
            ],
            Of(assembly, spans, "Code", "Lambda"));
        Assert.Equal(
            [Stretch("await Task.Yield();"), Stretch("var doubled = n * 2;"), Stretch("await Task.Delay(1);"), Stretch("return doubled + 1;")],
            Of(assembly, spans, "Code", "Async")[1..]);
        Assert.Equal(
            [Stretch("j = 0"), Stretch("j++"), Stretch("yield return j * j;")],
            Of(assembly, spans, "Code", "Iterator")[1..]);

        // The two arms of "?:" share one flag: only statements have flags.
        Assert.Equal(
            [Stretch("public static string Choose(int n) => n > 5 ? \"big\" : \"small\";"), Stretch("n > 5 ? \"big\" : \"small\"")],
            Of(assembly, spans, "Code", "Choose"));

        var hidden = assembly.GetTypes().Where(type => type.Name.StartsWith('<') && type.Namespace == "Sample").SelectMany(Methods).ToList();
        Assert.True(hidden.Count >= 6);
        Assert.All(hidden, method => Assert.Empty(spans.Of(Row(method))));
    }

    [Fact]
    public void A_method_spread_over_two_files_has_its_flags_in_both()
    {
        var assembly = Compile();
        var spans = ProbeMap.Read(assembly)!;
        var split = assembly.GetType("Sample.Split", throwOnError: true)!;

        // The values the fields start with are set in the one constructor, which nobody wrote.
        Assert.Equal(
            [Stretch("11"), Stretch("22", SecondFile)],
            spans.Of(Row(split.GetConstructor(Type.EmptyTypes)!)));

        using var reached = new Reached(only: one => one == assembly);
        Activator.CreateInstance(split);
        Assert.Equal([Place("11"), Place("22", SecondFile)], Drained(reached));
    }

    [Theory]
    [InlineData(100)]
    [InlineData(10_000)]
    public void A_flag_can_move_back_by_a_large_number_of_columns(int padding)
    {
        // Roslyn emits the return before the condition. Exercise both wider signed encodings.
        var statement = $"if (ok){new string(' ', padding)}return 1;";
        var code = $$"""
            namespace Sample;
            public static class Wide
            {
                public static int Run(bool ok)
                {
                    {{statement}}
                    return 0;
                }
            }
            """;
        var assembly = Compile(sources: [("/sample/Wide.cs", code)]);
        var ranges = Of(assembly, ProbeMap.Read(assembly)!, "Wide", "Run");
        var jump = statement.IndexOf("return", StringComparison.Ordinal) - statement.IndexOf("ok", StringComparison.Ordinal);
        Assert.Equal(jump, ranges[1].Column - ranges[2].Column);
        Assert.Equal(ranges[1].Line, ranges[2].Line);
    }

    [Fact]
    public void A_table_too_big_for_short_references_is_read_too()
    {
        // 20000 methods, one on each line. Their spans take more than 65535 bytes, so references
        // to them take 4 bytes and not 2, and lines beyond 16383 take 4 bytes in place of 1 or 2.
        const int Count = 20000;
        var lines = new List<string> { "namespace Big;", "public static class Many", "{" };
        lines.AddRange(Enumerable.Range(0, Count).Select(number => $"    public static int M{number}(int n) {{ n += {number}; return n; }}"));
        lines.Add("}");
        var assembly = Compile(sources: [("/big/Many.cs", string.Join('\n', lines))]);

        using var resource = assembly.GetManifestResourceStream(ProbeMap.Resource)!;
        using var header = new BinaryReader(resource);
        byte[] prefix = [.. "DAMD"u8, 0, 2];
        Assert.Equal(prefix, header.ReadBytes(prefix.Length));
        _ = header.ReadInt32(); // documents
        _ = header.ReadInt32(); // methods
        _ = header.ReadInt32(); // GUID heap size
        Assert.True(header.ReadInt32() > ushort.MaxValue);
        var spans = ProbeMap.Read(assembly)!;
        var many = assembly.GetType("Big.Many", throwOnError: true)!;
        foreach (var number in (int[])[0, 1, 127, 128, 5000, 16379, 16380, 16381, 16382, Count - 1])
        {
            var line = lines[number + 3];
            var first = $"n += {number};";
            Assert.Equal(
                [
                    new("Many.cs", number + 4, 5, number + 4, line.Length + 1),
                    new("Many.cs", number + 4, line.IndexOf(first, StringComparison.Ordinal) + 1, number + 4, line.IndexOf(first, StringComparison.Ordinal) + 1 + first.Length),
                    new("Many.cs", number + 4, line.IndexOf("return n;", StringComparison.Ordinal) + 1, number + 4, line.IndexOf("return n;", StringComparison.Ordinal) + 10),
                ],
                spans.Of(Row(many.GetMethod($"M{number}")!)));
        }

        using var reached = new Reached(only: one => one == assembly);
        Assert.Equal(Count - 1 + 5, many.GetMethod($"M{Count - 1}")!.Invoke(null, [5]));
        Assert.Equal(
            [$"Many.cs:{Count + 3}:5", $"Many.cs:{Count + 3}:{lines[^2].IndexOf("n +=", StringComparison.Ordinal) + 1}", $"Many.cs:{Count + 3}:{lines[^2].IndexOf("return", StringComparison.Ordinal) + 1}"],
            Drained(reached));
    }

    [Fact]
    public void Bytes_that_are_not_such_a_table_are_refused()
    {
        var assembly = Compile();
        using var resource = assembly.GetManifestResourceStream(ProbeMap.Resource)!;
        var data = new byte[resource.Length];
        resource.ReadExactly(data);

        byte[] wrongSignature = [.. "DAMX"u8, 0, 2];
        byte[] wrongVersion = [.. "DAMD"u8, 0, 3];
        Assert.Throws<InvalidDataException>(() => ProbeMap.Read([]));
        Assert.Throws<InvalidDataException>(() => ProbeMap.Read([.. wrongSignature, .. data[wrongSignature.Length..]]));
        Assert.Throws<InvalidDataException>(() => ProbeMap.Read([.. wrongVersion, .. data[wrongVersion.Length..]]));
        Assert.Throws<InvalidDataException>(() => ProbeMap.Read(data[..^1]));
        Assert.Throws<InvalidDataException>(() => ProbeMap.Read([.. data, 0]));
    }

    [Fact]
    public void The_first_time_code_runs_its_places_are_reported_and_the_second_time_nothing_is()
    {
        var assembly = Compile();
        using var reached = new Reached(only: one => one == assembly);
        Assert.Null(reached.Drain());

        Call(assembly, "Loop", 3);
        var first = Drained(reached);
        Call(assembly, "Loop", 3);

        Exactly(first, Place("public static int Loop"), Place("var sum = 0;"), Place("i = 0"), Place("i++"), Place("sum += i;"), Place("return sum;"));
        Assert.Null(reached.Drain());
    }

    [Fact]
    public void A_branch_that_is_not_taken_is_not_reported_until_it_is_taken()
    {
        var assembly = Compile();
        using var reached = new Reached(only: one => one == assembly);

        Call(assembly, "Branch", 1);
        var taken = Drained(reached);

        Assert.Contains(Place("n > 0"), taken);
        Assert.Contains(Place("return \"positive\";"), taken);
        Assert.DoesNotContain(Place("return \"not positive\";"), taken);

        Call(assembly, "Branch", 0);
        Assert.Equal([Place("return \"not positive\";")], Drained(reached));
    }

    [Fact]
    public void The_same_goes_for_a_catch_block_and_for_the_cases_of_a_switch()
    {
        var assembly = Compile();
        using var reached = new Reached(only: one => one == assembly);

        Call(assembly, "Guard", "7");
        var quiet = Drained(reached);
        Assert.Contains(Place("log += \"try;\";"), quiet);
        Assert.Contains(Place("log += \"finally\";"), quiet);
        Assert.DoesNotContain(Place("log += \"catch;\";"), quiet);

        Call(assembly, "Guard", "seven");
        Assert.Equal([Place("log += \"catch;\";")], Drained(reached));

        Call(assembly, "Switch", 2);
        var two = Drained(reached);
        Assert.Contains(Place("return \"two\";"), two);
        Assert.DoesNotContain(Place("return \"three\";"), two);
        Assert.DoesNotContain(Place("return \"many\";"), two);

        Call(assembly, "Switch", 9);
        Assert.Equal([Place("return \"many\";")], Drained(reached));
    }

    [Fact]
    public async Task Lambdas_async_methods_and_iterators_report_the_places_in_the_code_as_it_was_written()
    {
        var assembly = Compile();
        using var reached = new Reached(only: one => one == assembly);

        Call(assembly, "Lambda", new[] { 1, 3 });
        var odd = Drained(reached);
        Assert.Contains(Place("n % 2 == 0"), odd);
        Assert.DoesNotContain(Place("n * 10"), odd);

        Call(assembly, "Lambda", new[] { 2 });
        Assert.Equal([Place("n * 10")], Drained(reached));

        Assert.Equal(7, await (Task<int>)Call(assembly, "Async", 3)!);
        var awaited = Drained(reached);
        Assert.Contains(Place("await Task.Yield();"), awaited);
        Assert.Contains(Place("var doubled = n * 2;"), awaited);
        Assert.Contains(Place("return doubled + 1;"), awaited);

        // An iterator runs nothing until it is asked for its first item.
        var squares = (IEnumerable<int>)Call(assembly, "Iterator", 2)!;
        Assert.Null(reached.Drain());
        Assert.Equal([0, 1], squares);
        Assert.Contains(Place("yield return j * j;"), Drained(reached));
    }

    [Fact]
    public void A_place_that_several_flags_stand_for_is_reported_once()
    {
        var assembly = Compile();
        var spans = ProbeMap.Read(assembly)!;
        var counter = assembly.GetType("Sample.Counter", throwOnError: true)!;
        using var reached = new Reached(only: one => one == assembly);

        // The field's first value is set in both constructors, and each has a flag for it.
        Assert.Contains(Stretch("1234"), spans.Of(Row(counter.GetConstructor(Type.EmptyTypes)!)));
        Assert.Contains(Stretch("1234"), spans.Of(Row(counter.GetConstructor([typeof(int)])!)));

        var made = Activator.CreateInstance(counter);
        Exactly(Drained(reached), Place("public Counter() { }"), Place("1234"));

        Activator.CreateInstance(counter, 5);
        Exactly(Drained(reached), Place("public Counter(int start)"), Place("_count = start;"));

        // The two halves of a property each have a flag for the property as a whole.
        var kept = counter.GetProperty("Kept")!;
        kept.GetValue(made);
        Exactly(Drained(reached), Place("public int Kept"), Place("get;"));
        kept.SetValue(made, 3);
        Assert.Equal([Place("set;")], Drained(reached));
    }

    [Fact]
    public void Places_in_generated_source_are_not_reported()
    {
        var assembly = Compile();
        var spans = ProbeMap.Read(assembly)!;
        var up = assembly.GetType("Sample.Made", throwOnError: true)!.GetMethod("Up")!;
        using var reached = new Reached(only: one => one == assembly);

        // The compiler made flags for it all the same.
        Assert.Equal(2, spans.Of(Row(up)).Length);
        Assert.All(spans.Of(Row(up)), span => Assert.Equal(MadeFile, span.File));

        Assert.Equal(8, Call(assembly, "Generated", 7));
        Exactly(Drained(reached), Place("public static int Generated"), Place("Made.Up(n)"));
        Assert.Equal(1, up.Invoke(null, [0]));
        Assert.Null(reached.Drain());
    }

    [Fact]
    public void Asking_again_when_nothing_is_new_makes_nothing_and_looks_at_no_method_that_is_done()
    {
        var assembly = Compile();
        using var reached = new Reached(only: one => one == assembly);

        // Every statement of these two has run, and one of Branch's has not.
        Call(assembly, "Loop", 3);
        Call(assembly, "Choose", 3);
        Assert.Equal(8, Drained(reached).Count);
        Assert.Equal(0, reached.Watching);

        Call(assembly, "Branch", 1);
        Assert.Equal(3, Drained(reached).Count);
        Assert.Equal(1, reached.Watching);

        Assert.Null(reached.Drain());
        var before = GC.GetAllocatedBytesForCurrentThread();
        for (var times = 0; times < 1000; times++)
        {
            reached.Drain();
        }

        Assert.Equal(0, GC.GetAllocatedBytesForCurrentThread() - before);

        Call(assembly, "Branch", 0);
        Assert.Single(Drained(reached));
        Assert.Equal(0, reached.Watching);
    }

    [Fact]
    public void Many_threads_at_once_lose_no_place_and_report_none_twice()
    {
        var image = Image();

        var alone = Assembly.Load(image);
        using var reachedAlone = new Reached(only: one => one == alone);
        Results(alone);
        var expected = Drained(reachedAlone).Order(StringComparer.Ordinal).ToList();
        Assert.True(expected.Count > 40);
        Assert.Equal(expected.Count, expected.Distinct().Count());

        for (var round = 0; round < 25; round++)
        {
            // A fresh copy of the assembly has reached nothing yet.
            var assembly = Assembly.Load(image);
            using var reached = new Reached(only: one => one == assembly);
            using var together = new Barrier(12);
            var threads = Enumerable.Range(0, together.ParticipantCount)
                .Select(_ => new Thread(() =>
                {
                    together.SignalAndWait();
                    Results(assembly);
                }))
                .ToList();
            threads.ForEach(thread => thread.Start());

            // The places are asked for while the threads are still running, as well as after.
            var seen = new List<string>();
            while (threads.Exists(thread => thread.IsAlive))
            {
                seen.AddRange(Drained(reached));
            }

            threads.ForEach(thread => thread.Join());
            seen.AddRange(Drained(reached));

            Assert.Equal(expected, seen.Order(StringComparer.Ordinal));
            Assert.Null(reached.Drain());
        }
    }

    [Fact]
    public void An_assembly_that_is_loaded_later_is_found_too()
    {
        var image = Image(out var name);
        using var reached = new Reached(only: one => one.GetName().Name == name);
        Assert.Null(reached.Drain());
        Assert.Empty(reached.Inventory());

        var assembly = Assembly.Load(image);
        Assert.Contains(Place("return \"positive\";"), reached.Inventory());
        Assert.Null(reached.Drain());
        Call(assembly, "Branch", 1);

        Assert.Contains(Place("return \"positive\";"), Drained(reached));
    }

    [Fact]
    public void An_assembly_without_probes_reports_nothing()
    {
        var plain = Compile(probes: false);
        using var reached = new Reached(only: one => one == plain);

        Results(plain);

        Assert.Null(reached.Drain());
    }

    [Fact]
    public void What_is_added_to_the_SUT_is_one_class_that_nobody_else_sees_and_that_has_no_flags_itself()
    {
        var plain = Compile(probes: false);
        var assembly = Compile();
        var spans = ProbeMap.Read(assembly)!;

        // The hidden classes the compiler makes for lambdas are left aside: one of them changes,
        // because a lambda now takes its method's flags with it.
        var added = assembly.GetTypes().Select(type => type.FullName!).Except(plain.GetTypes().Select(type => type.FullName!))
            .Where(type => !type.StartsWith("Sample.", StringComparison.Ordinal))
            .ToList();
        Assert.Equal(["<PrivateImplementationDetails>", "Microsoft.CodeAnalysis.Runtime.Instrumentation"], added.Order(StringComparer.Ordinal));
        Assert.Equal(
            plain.GetReferencedAssemblies().Select(reference => reference.Name).Order(StringComparer.Ordinal),
            assembly.GetReferencedAssemblies().Select(reference => reference.Name).Order(StringComparer.Ordinal));

        var helper = assembly.GetType("Microsoft.CodeAnalysis.Runtime.Instrumentation", throwOnError: true)!;
        Assert.False(helper.IsVisible);
        Assert.All(Methods(helper), method => Assert.Empty(spans.Of(Row(method))));
    }

    [Fact]
    public void What_is_added_to_the_SUT_can_be_compiled_by_an_old_compiler_with_every_warning_on()
    {
        var tree = CSharpSyntaxTree.ParseText(
            SourceText.From(System.IO.File.ReadAllText(Asset("Instrumentation.g.cs")), Encoding.UTF8),
            new CSharpParseOptions(LanguageVersion.CSharp7_3),
            path: "Instrumentation.g.cs",
            cancellationToken: TestContext.Current.CancellationToken);
        var compilation = CSharpCompilation.Create(
            "Old",
            [tree],
            References(),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, warningLevel: 9999));

        Assert.Empty(compilation.GetDiagnostics(TestContext.Current.CancellationToken).Where(diagnostic => diagnostic.Severity >= DiagnosticSeverity.Info));
    }

    [Fact]
    public void Only_completed_child_reports_contribute_and_shared_hits_are_reported_once()
    {
        using var reports = new ProbeReports();
        using var parent = new Reached(only: _ => false, reports: reports);
        var directory = Environment.GetEnvironmentVariable(ProbeReports.DirectoryVariable)!;
        System.IO.File.WriteAllLines(Path.Combine(directory, "unfinished"), ["+ignored"]);
        System.IO.File.WriteAllLines(Path.Combine(directory, "a.complete"), ["+shared", "-unused"]);
        System.IO.File.WriteAllLines(Path.Combine(directory, "b.complete"), ["+shared", "+other"]);
        Exactly(Drained(parent), "shared", "other");
        System.IO.File.WriteAllLines(Path.Combine(directory, "c.complete"), ["+other"]);
        Assert.Null(parent.Drain());

        var inventory = Path.Combine(directory, "inventory");
        reports.WriteInventory(inventory, parent);
        Exactly(System.IO.File.ReadAllLines(inventory), "shared", "other", "unused");
    }

    [Fact]
    public void The_inventory_distinguishes_shared_files_and_equal_basenames()
    {
        var sources = new[] { "One/a", "One/b", "Two/a" }
            .Select((path, i) => ($"/_reglur/{path}/Same.cs", $"static class C{i} {{ public static int F() => 1; }}"))
            .ToArray();
        var assembly = Compile(sources: sources);
        using var reached = new Reached(only: one => one == assembly);
        var inventory = reached.Inventory().ToList();
        Assert.Equal(6, inventory.Distinct().Count());
        Assert.Contains(inventory, place => place.StartsWith("One:a/Same.cs:", StringComparison.Ordinal));
        Assert.Contains(inventory, place => place.StartsWith("One:b/Same.cs:", StringComparison.Ordinal));
        Assert.Contains(inventory, place => place.StartsWith("Two:a/Same.cs:", StringComparison.Ordinal));
        Assert.Null(reached.Drain());
    }

    [Fact]
    public void A_project_marked_as_the_SUT_is_built_with_probes_when_the_build_asks_and_plain_when_it_does_not()
    {
        // The real build files, on two real projects: a SUT that knows nothing of Reglur, and a
        // project that refers to it as a driver's would.
        var directory = Path.Combine(Path.GetTempPath(), $"reglur-build-with-probes-{Guid.NewGuid():N}");
        var framework = $"net{Environment.Version.Major}.0";
        try
        {
            Directory.CreateDirectory(Path.Combine(directory, "Sut"));
            Directory.CreateDirectory(Path.Combine(directory, "Driver"));
            Directory.CreateDirectory(Path.Combine(directory, ".git"));
            System.IO.File.WriteAllText(Path.Combine(directory, ".git", "HEAD"), "ref: refs/heads/main\n");
            System.IO.File.WriteAllText(
                Path.Combine(directory, "Sut", "Sut.csproj"),
                $"""
                <Project Sdk="Microsoft.NET.Sdk">
                  <PropertyGroup>
                    <TargetFramework>{framework}</TargetFramework>
                    <Nullable>enable</Nullable>
                    <TreatWarningsAsErrors>true</TreatWarningsAsErrors>
                    <AnalysisLevel>latest-all</AnalysisLevel>
                    <GenerateDocumentationFile>true</GenerateDocumentationFile>
                  </PropertyGroup>
                </Project>
                """);
            System.IO.File.WriteAllText(
                Path.Combine(directory, "Sut", "Thing.cs"),
                """
                namespace Sut;

                /// <summary>A thing.</summary>
                public static class Thing
                {
                    /// <summary>Twice as much.</summary>
                    public static int Twice(int n)
                    {
                        return n * 2;
                    }
                }
                """);
            System.IO.File.WriteAllText(
                Path.Combine(directory, "Driver", "Driver.csproj"),
                $"""
                <Project Sdk="Microsoft.NET.Sdk">
                  <PropertyGroup>
                    <TargetFramework>{framework}</TargetFramework>
                    <OutputType>Exe</OutputType>
                  </PropertyGroup>
                  <ItemGroup>
                    <Reference Include="Reglur.Driver" HintPath="{typeof(DriverHost).Assembly.Location}" />
                    <ProjectReference Include="..\Sut\Sut.csproj" ReglurSut="true" />
                  </ItemGroup>
                  <Import Project="{Asset("Reglur.Probes.targets")}" />
                </Project>
                """);
            System.IO.File.WriteAllText(
                Path.Combine(directory, "Driver", "Use.cs"),
                """
                using var capture = Reglur.Driver.DriverHost.CaptureChildProbes();
                return Sut.Thing.Twice(2) == 4 ? 0 : 1;
                """);

            var built = Path.Combine(directory, "Driver", "bin", "Debug", framework, "Sut.dll");
            var own = Path.Combine(directory, "Sut", "bin", "Debug", framework, "Sut.dll");

            // In both orders, and each twice in a row.
            foreach (var probes in (bool[])[true, false, false, true, true, false])
            {
                Build(Path.Combine(directory, "Driver"), probes);

                var assembly = Assembly.Load(System.IO.File.ReadAllBytes(built));
                using var reached = new Reached(only: one => one == assembly);
                Assert.Equal(6, assembly.GetType("Sut.Thing", throwOnError: true)!.GetMethod("Twice")!.Invoke(null, [3]));
                string[] expected = probes ? ["Sut:Sut/Thing.cs:7:5", "Sut:Sut/Thing.cs:9:9"] : [];
                Assert.Equal(expected, Drained(reached));
                Assert.Equal(probes, ProbeMap.Read(assembly) is not null);
                using var reports = new ProbeReports();
                using var parent = new Reached(only: _ => false, reports: reports);
                using var child = Process.Start(Environment.GetEnvironmentVariable("DOTNET_HOST_PATH") ?? "dotnet",
                    [Path.Combine(Path.GetDirectoryName(built)!, "Driver.dll")])!;
                child.WaitForExit();
                Assert.Equal(0, child.ExitCode);
                Assert.Equal(expected, Drained(parent));
                Assert.Null(parent.Drain());
                var inventory = Path.Combine(directory, "inventory");
                reports.WriteInventory(inventory, parent);
                Assert.Equal(expected, System.IO.File.ReadAllLines(inventory));

                // The SUT's own output directory only ever has the plain one.
                if (System.IO.File.Exists(own))
                {
                    Assert.Null(ProbeMap.Read(Assembly.Load(System.IO.File.ReadAllBytes(own))));
                }
            }
        }
        finally
        {
            Directory.Delete(directory, recursive: true);
        }
    }

    [Fact]
    public void The_host_adds_what_a_step_reached_and_adds_nothing_when_nothing_is_new()
    {
        var assembly = Compile();
        using var reached = new Reached(only: one => one == assembly);

        var talk = Talk(
            _ => new Calling(assembly),
            reached,
            Start,
            """{"perform":{"action":"Branch 1","thorough":false}}""",
            """{"perform":{"action":"Branch 1","thorough":false}}""",
            """{"perform":{"action":"Branch 0","thorough":false}}""",
            """{"together":{"actions":["Branch 0","Branch 1"],"thorough":false}}""",
            """{"together":{"actions":["Switch 3","Branch 1"],"thorough":false}}""",
            """{"together":{"actions":["Switch 3","Branch 1"],"thorough":false}}""",
            "\"stop\"");

        Assert.Equal("", talk.Errors);
        Assert.Equal(0, talk.ExitCode);
        Assert.Equal("\"started\"", talk.Answers[0]);

        var first = JsonNode.Parse(talk.Answers[1])!["performed"]!;
        Assert.Equal("positive", first["returned"]!.GetValue<string>());
        Exactly(
            first["reached"]!.AsArray().Select(place => place!.GetValue<string>()),
            Place("public static string Branch"), Place("n > 0"), Place("return \"positive\";"));

        Assert.Equal("""{"performed":{"returned":"positive"}}""", talk.Answers[2]);
        Assert.Equal(
            "{\"performed\":{\"returned\":\"not positive\",\"reached\":[\"" + Place("return \"not positive\";") + "\"]}}",
            talk.Answers[3]);

        Assert.Equal("""{"performedTogether":{"returned":["not positive","positive"]}}""", talk.Answers[4]);
        var together = JsonNode.Parse(talk.Answers[5])!["performedTogether"]!;
        Assert.Equal(["three", "positive"], together["returned"]!.AsArray().Select(one => one!.GetValue<string>()));
        Exactly(
            together["reached"]!.AsArray().Select(place => place!.GetValue<string>()),
            Place("public static string Switch"), Place("switch (n)", offset: 8), Place("return \"three\";"));
        Assert.Equal("""{"performedTogether":{"returned":["three","positive"]}}""", talk.Answers[6]);
    }

    [Fact]
    public void What_starting_the_SUT_reached_goes_with_the_first_step_after_it()
    {
        var assembly = Compile();
        using var reached = new Reached(only: one => one == assembly);

        var talk = Talk(
            _ =>
            {
                Call(assembly, "Loop", 2);
                return new Calling(assembly);
            },
            reached,
            Start,
            """{"perform":{"action":"Branch 1","thorough":false}}""",
            Start,
            """{"perform":{"action":"Branch 1","thorough":false}}""",
            "\"stop\"");

        Assert.Equal("", talk.Errors);
        Assert.Equal("\"started\"", talk.Answers[0]);
        var places = JsonNode.Parse(talk.Answers[1])!["performed"]!["reached"]!.AsArray().Select(place => place!.GetValue<string>()).ToList();
        Assert.Contains(Place("sum += i;"), places);
        Assert.Contains(Place("return \"positive\";"), places);
        Assert.Equal(["\"started\"", """{"performed":{"returned":"positive"}}"""], talk.Answers[2..]);
    }

    [Fact]
    public void The_host_never_adds_it_for_a_SUT_without_probes()
    {
        var plain = Compile(probes: false);
        using var reached = new Reached(only: one => one == plain);

        var talk = Talk(
            _ => new Calling(plain),
            reached,
            Start,
            """{"perform":{"action":"Branch 1","thorough":true}}""",
            """{"together":{"actions":["Branch 0","Switch 1"],"thorough":true}}""",
            "\"stop\"");

        Assert.Equal("", talk.Errors);
        Assert.Equal(
            [
                "\"started\"",
                """{"performed":{"returned":"positive"}}""",
                """{"performedTogether":{"returned":["not positive","one"]}}""",
            ],
            talk.Answers);
    }

    [Fact]
    public void The_host_as_tests_use_it_never_adds_it_even_with_probes()
    {
        var assembly = Compile();
        using var input = new StringReader(string.Join('\n', Start, """{"perform":{"action":"Branch 1","thorough":true}}"""));
        using var output = new StringWriter();
        using var errors = new StringWriter();

        Assert.Equal(0, DriverHost.Serve("f", _ => new Calling(assembly), input, output, errors));

        Assert.EndsWith("""{"performed":{"returned":"positive"}}""", output.ToString().TrimEnd(), StringComparison.Ordinal);
    }

    private const string Start = """{"start":{"scenario":"a walk through the code","run":"k7f3q2-014"}}""";

    /// <summary>
    /// A session whose actions are calls into the compiled code: <c>Branch 1</c> is
    /// <c>Code.Branch(1)</c>. It has no observers and announces nothing.
    /// </summary>
    private sealed class Calling(Assembly assembly) : ISession
    {
        public JsonObject Perform(JsonNode action, bool thorough, CancellationToken cancellation) =>
            new() { ["returned"] = Carry(action) };

        public JsonObject PerformTogether(IReadOnlyList<JsonNode> actions, bool thorough, CancellationToken cancellation) =>
            new() { ["returned"] = new JsonArray([.. actions.Select(Carry)]) };

        private JsonNode Carry(JsonNode action)
        {
            var words = action.GetValue<string>().Split(' ');
            return JsonValue.Create((string)Call(assembly, words[0], int.Parse(words[1]))!);
        }
    }

    private sealed record Conversation(int ExitCode, string[] Answers, string Errors);

    private static Conversation Talk(Func<Run, ISession> start, Reached reached, params string[] requests)
    {
        using var input = new StringReader(string.Join('\n', requests));
        using var output = new StringWriter();
        using var errors = new StringWriter();
        var exitCode = DriverHost.Serve("f", start, input, output, errors, reached);
        return new(exitCode, output.ToString().Split('\n', StringSplitOptions.RemoveEmptyEntries | StringSplitOptions.TrimEntries), errors.ToString());
    }

    /// <summary>Checks that the places are these and no others, in whichever order.</summary>
    private static void Exactly(IEnumerable<string> places, params string[] expected) =>
        Assert.Equal(expected.Order(StringComparer.Ordinal), places.Order(StringComparer.Ordinal));

    /// <summary>What was reached since the last time of asking, as a list that may be empty.</summary>
    private static List<string> Drained(Reached reached) =>
        [.. (reached.Drain() ?? []).Select(place => place!.GetValue<string>())];

    /// <summary>
    /// The stretch of source that a piece of its text takes up, as the compiler's table should
    /// have it. The piece is all on one line.
    /// </summary>
    private static SourceRange Stretch(string piece, string file = File)
    {
        var source = Sources.Single(one => one.Path.EndsWith("/" + file, StringComparison.Ordinal)).Text.ReplaceLineEndings("\n");
        var at = source.IndexOf(piece, StringComparison.Ordinal);
        Assert.True(at >= 0, $"The source has no '{piece}'.");
        Assert.True(source.IndexOf(piece, at + 1, StringComparison.Ordinal) < 0, $"The source has '{piece}' more than once.");
        var line = source[..at].Count(letter => letter == '\n') + 1;
        var column = at - source.LastIndexOf('\n', at);
        return new(file, line, column, line, column + piece.Length);
    }

    /// <summary>
    /// The place where a piece of the source starts, as the runner is told, or the place so many
    /// characters to the right of that.
    /// </summary>
    private static string Place(string piece, string file = File, int offset = 0)
    {
        var stretch = Stretch(piece, file);
        return (stretch with { Column = stretch.Column + offset }).Place;
    }

    /// <summary>The methods and constructors a type declares.</summary>
    private static IEnumerable<MethodBase> Methods(Type type)
    {
        const BindingFlags All = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance | BindingFlags.Static | BindingFlags.DeclaredOnly;
        return [.. type.GetMethods(All), .. type.GetConstructors(All)];
    }

    /// <summary>A method's row in the compiler's table: its number in the assembly's table of methods, less 1.</summary>
    private static int Row(MethodBase method) => (method.MetadataToken & 0xFFFFFF) - 1;

    private static SourceRange[] Of(Assembly assembly, ProbeMap spans, string type, string method) =>
        spans.Of(Row(assembly.GetType($"Sample.{type}", throwOnError: true)!.GetMethod(method)!));

    private static object? Call(Assembly assembly, string method, params object[] arguments) =>
        assembly.GetType("Sample.Code", throwOnError: true)!.GetMethod(method)!.Invoke(null, arguments);

    /// <summary>What the compiled code gives for a fixed set of calls that goes down every path in it.</summary>
    private static string[] Results(Assembly assembly)
    {
        var counter = assembly.GetType("Sample.Counter", throwOnError: true)!;
        var next = counter.GetMethod("Next")!;
        var kept = counter.GetProperty("Kept")!;
        var split = assembly.GetType("Sample.Split", throwOnError: true)!;
        var thrown = Assert.Throws<TargetInvocationException>(() => Call(assembly, "Fail", "the floor is wet"));
        var withKept = Activator.CreateInstance(counter);
        kept.SetValue(withKept, 8);
        return
        [
            $"{Call(assembly, "Branch", 1)}",
            $"{Call(assembly, "Branch", 0)}",
            $"{Call(assembly, "Loop", 0)}",
            $"{Call(assembly, "Loop", 5)}",
            $"{Call(assembly, "Guard", "7")}",
            $"{Call(assembly, "Guard", "seven")}",
            .. Enumerable.Range(0, 5).Select(n => $"{Call(assembly, "Switch", n)}"),
            $"{Call(assembly, "Lambda", new[] { 1, 2, 3, 4 })}",
            $"{((Task<int>)Call(assembly, "Async", 3)!).GetAwaiter().GetResult()}",
            string.Join(',', (IEnumerable<int>)Call(assembly, "Iterator", 4)!),
            $"{Call(assembly, "Choose", 1)}",
            $"{Call(assembly, "Generated", 1)}",
            $"{thrown.InnerException!.GetType().Name}: {thrown.InnerException.Message}",
            $"{next.Invoke(Activator.CreateInstance(counter), null)}",
            $"{next.Invoke(Activator.CreateInstance(counter, 5), null)}",
            $"{kept.GetValue(withKept)}",
            $"{split.GetMethod("First")!.Invoke(Activator.CreateInstance(split), null)}",
            $"{split.GetMethod("Second")!.Invoke(Activator.CreateInstance(split), null)}",
        ];
    }

    /// <summary>Builds a project with the real <c>dotnet build</c>, with probes or without.</summary>
    private static void Build(string project, bool probes)
    {
        var start = new ProcessStartInfo(Environment.GetEnvironmentVariable("DOTNET_HOST_PATH") ?? "dotnet")
        {
            WorkingDirectory = project,
            RedirectStandardOutput = true,
            RedirectStandardError = true,
        };

        // Nothing is left running that would hold on to the directory.
        foreach (var argument in (string[])["build", "--nologo", "-v", "q", "-nodeReuse:false", "-p:UseSharedCompilation=false", .. probes ? ["-p:ReglurProbes=true"] : (string[])[]])
        {
            start.ArgumentList.Add(argument);
        }

        using var build = Process.Start(start)!;
        var errors = build.StandardError.ReadToEndAsync();
        var output = build.StandardOutput.ReadToEnd();
        build.WaitForExit();
        Assert.True(build.ExitCode == 0, $"dotnet build failed:\n{output}\n{errors.Result}");
        Assert.Contains("0 Warning(s)", output, StringComparison.Ordinal);
    }

    /// <summary>One of the files a build with probes uses. The tests' project copies them next to the tests.</summary>
    private static string Asset(string name)
    {
        var path = Path.Combine(AppContext.BaseDirectory, "Probes", name);
        Assert.True(System.IO.File.Exists(path), $"Expected {path}.");
        return path;
    }

    private static IEnumerable<MetadataReference> References() =>
        ((string)AppContext.GetData("TRUSTED_PLATFORM_ASSEMBLIES")!).Split(Path.PathSeparator)
            .Select(reference => MetadataReference.CreateFromFile(reference));

    /// <summary>The code, compiled and loaded. Every call gives a new assembly, which has reached nothing yet.</summary>
    private static Assembly Compile(
        bool probes = true,
        OptimizationLevel optimization = OptimizationLevel.Debug,
        (string Path, string Text)[]? sources = null) =>
        Assembly.Load(Image(out _, probes, optimization, sources));

    private static byte[] Image() => Image(out _);

    /// <summary>
    /// The code, compiled into an assembly with a name of its own. With probes it is compiled as
    /// <c>Reglur.Probes.Sut.targets</c> has a SUT compiled: instrumented, and with
    /// <c>Instrumentation.g.cs</c> in it.
    /// </summary>
    private static byte[] Image(
        out string name,
        bool probes = true,
        OptimizationLevel optimization = OptimizationLevel.Debug,
        (string Path, string Text)[]? sources = null)
    {
        name = $"Sample{Interlocked.Increment(ref _built)}";
        var parsing = new CSharpParseOptions(LanguageVersion.Preview);
        var trees = (sources ?? Sources)
            .Select(source => CSharpSyntaxTree.ParseText(SourceText.From(source.Text, Encoding.UTF8), parsing, source.Path))
            .ToList();
        if (probes)
        {
            var helper = Asset("Instrumentation.g.cs");
            trees.Add(CSharpSyntaxTree.ParseText(SourceText.From(System.IO.File.ReadAllText(helper), Encoding.UTF8), parsing, helper));
        }

        var compilation = CSharpCompilation.Create(
            name,
            trees,
            References(),
            new CSharpCompilationOptions(
                OutputKind.DynamicallyLinkedLibrary,
                optimizationLevel: optimization,
                nullableContextOptions: NullableContextOptions.Enable));

        using var assembly = new MemoryStream();
        var result = compilation.Emit(
            assembly,
            options: new EmitOptions(instrumentationKinds: probes ? [InstrumentationKind.TestCoverage] : []));
        Assert.Empty(result.Diagnostics.Where(diagnostic => diagnostic.Severity >= DiagnosticSeverity.Warning));
        return assembly.ToArray();
    }
}
