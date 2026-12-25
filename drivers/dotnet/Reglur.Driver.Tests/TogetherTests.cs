using System.Reflection;
using System.Text.Json.Nodes;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Xunit;

namespace Reglur.Driver.Tests;

/// <summary>
/// Actions carried out at the same moment, by a driver built on what the generator writes. The
/// generated code and a small driver written here are compiled and loaded, and the host talks to
/// them as the runner would.
/// </summary>
public sealed class TogetherTests
{
    private const string Vocabulary = """
        {
          "reglur": 1,
          "rulebook": "a meeting place",
          "fingerprint": "42",
          "actions": [
            { "name": "meet", "inputs": [ { "name": "who", "type": "string" } ] },
            { "name": "goFirst", "inputs": [ { "name": "who", "type": "string" } ] },
            { "name": "goSecond", "inputs": [ { "name": "who", "type": "string" } ] },
            { "name": "trip", "inputs": [ { "name": "why", "type": "string" } ] }
          ],
          "returned": "string",
          "announced": "string",
          "observers": [
            { "name": "board", "shownAs": "the board", "slow": false, "view": { "ref": "Board" } },
            { "name": "archive", "shownAs": "the archive", "slow": true, "view": { "ref": "Board" } }
          ],
          "types": {
            "Board": { "record": [ { "name": "finished", "type": "nat" } ] }
          }
        }
        """;

    /// <summary>
    /// A driver whose actions say something about when they ran. <c>meet</c> finishes only if two
    /// of them are running at once. <c>goSecond</c> finishes only after a <c>goFirst</c> has.
    /// </summary>
    private const string Place = """
        using Demo.Driver.Rulebook;

        namespace Demo.Driver;

        public static class Entry
        {
            public static global::Reglur.Driver.ISession Start(global::Reglur.Driver.Run run) => new Place();
        }

        internal sealed class Place : Rulebook.Driver
        {
            private static readonly System.TimeSpan Patience = System.TimeSpan.FromSeconds(30);

            private readonly System.Threading.Barrier _meeting = new(2);
            private readonly System.Threading.ManualResetEventSlim _firstIsDone = new();
            private int _finished;

            protected override string Meet(string who)
            {
                if (!_meeting.SignalAndWait(Patience))
                {
                    throw new System.InvalidOperationException($"{who} waited alone");
                }

                return Finish(who);
            }

            protected override string GoFirst(string who)
            {
                var said = Finish(who);
                _firstIsDone.Set();
                return said;
            }

            protected override string GoSecond(string who)
            {
                if (!_firstIsDone.Wait(Patience))
                {
                    throw new System.InvalidOperationException($"{who} waited for nobody");
                }

                return Finish(who);
            }

            protected override string Trip(string why) => throw new System.InvalidOperationException(why);

            protected override Board Board() => new(System.Threading.Volatile.Read(ref _finished));

            protected override Board Archive() => new(System.Threading.Volatile.Read(ref _finished));

            private string Finish(string who)
            {
                Announce($"{who} is here");
                System.Threading.Interlocked.Increment(ref _finished);
                return $"hello {who}";
            }
        }
        """;

    private const string Start = """{"start":{"scenario":"two arrive at once","run":"k7f3q2-014"}}""";

    private static readonly Lazy<Func<Run, ISession>> Built = new(() => Build(Vocabulary, Place));

    [Fact]
    public void A_malformed_group_does_not_start_even_its_valid_members()
    {
        var session = Built.Value(new Run("group", "invalid second action"));
        var first = JsonNode.Parse("""{"goFirst":{"who":"Ann"}}""")!;
        var malformed = JsonNode.Parse("""{"goSecond":{}}""")!;
        Assert.Throws<DriverException>(() => session.PerformTogether([first, malformed], false, CancellationToken.None));

        var next = session.Perform(first, false, CancellationToken.None);
        Assert.Equal(1, next["sightings"]![0]!["view"]!["finished"]!.GetValue<int>());
    }

    [Fact]
    public void Two_actions_taken_together_are_running_at_the_same_time()
    {
        var talk = Talk(
            Start,
            """{"together":{"actions":[{"meet":{"who":"Ann"}},{"meet":{"who":"Bo"}}],"thorough":false}}""");

        Assert.Equal("", talk.Errors);
        Assert.Equal(0, talk.ExitCode);
        Assert.Contains("\"returned\":[\"hello Ann\",\"hello Bo\"]", talk.Answers[1], StringComparison.Ordinal);
    }

    [Fact]
    public void What_each_handed_back_is_in_the_order_listed_even_when_the_first_finishes_last()
    {
        var talk = Talk(
            Start,
            """{"together":{"actions":[{"goSecond":{"who":"Ann"}},{"goFirst":{"who":"Bo"}}],"thorough":false}}""");

        Assert.Equal("", talk.Errors);
        Assert.Equal(
            [
                "\"started\"",
                """{"performedTogether":{"returned":["hello Ann","hello Bo"],"announced":["Bo is here","Ann is here"],"sightings":[{"observer":"the board","view":{"finished":2}}]}}""",
            ],
            talk.Answers);
    }

    [Fact]
    public void Slow_observers_are_asked_after_actions_together_only_at_thorough_steps()
    {
        var talk = Talk(
            Start,
            """{"together":{"actions":[{"goFirst":{"who":"Ann"}},{"goFirst":{"who":"Bo"}},{"goSecond":{"who":"Cy"}}],"thorough":true}}""");

        Assert.Equal("", talk.Errors);
        Assert.EndsWith(
            """
            "sightings":[{"observer":"the board","view":{"finished":3}},{"observer":"the archive","view":{"finished":3}}]}}
            """,
            talk.Answers[1],
            StringComparison.Ordinal);
        Assert.Contains("\"returned\":[\"hello Ann\",\"hello Bo\",\"hello Cy\"]", talk.Answers[1], StringComparison.Ordinal);
    }

    [Fact]
    public void What_was_announced_is_handed_over_once_and_not_again_at_the_next_step()
    {
        var talk = Talk(
            Start,
            """{"together":{"actions":[{"goSecond":{"who":"Ann"}},{"goFirst":{"who":"Bo"}}],"thorough":false}}""",
            """{"perform":{"action":{"goFirst":{"who":"Cy"}},"thorough":false}}""",
            """{"together":{"actions":[{"meet":{"who":"Di"}},{"meet":{"who":"Ed"}}],"thorough":false}}""");

        Assert.Equal("", talk.Errors);
        Assert.Equal(
            """{"performed":{"returned":"hello Cy","announced":["Cy is here"],"sightings":[{"observer":"the board","view":{"finished":3}}]}}""",
            talk.Answers[2]);
        Assert.Contains("\"announced\":[\"", talk.Answers[3], StringComparison.Ordinal);
        Assert.DoesNotContain("Cy is here", talk.Answers[3], StringComparison.Ordinal);
        Assert.Contains("Di is here", talk.Answers[3], StringComparison.Ordinal);
        Assert.Contains("Ed is here", talk.Answers[3], StringComparison.Ordinal);
    }

    [Fact]
    public void An_action_that_throws_while_others_run_fails_as_it_would_alone()
    {
        var alone = Talk(Start, """{"perform":{"action":{"trip":{"why":"the floor is wet"}},"thorough":false}}""");
        var together = Talk(
            Start,
            """{"together":{"actions":[{"goFirst":{"who":"Ann"}},{"trip":{"why":"the floor is wet"}}],"thorough":false}}""");

        Assert.Equal(1, alone.ExitCode);
        Assert.Equal(1, together.ExitCode);
        Assert.Equal(["\"started\""], together.Answers);
        Assert.Contains("action 1 since the last start", together.Errors, StringComparison.Ordinal);
        Assert.Contains("System.InvalidOperationException: the floor is wet", alone.Errors, StringComparison.Ordinal);
        Assert.Contains("System.InvalidOperationException: the floor is wet", together.Errors, StringComparison.Ordinal);
        Assert.Contains("Place.Trip", together.Errors, StringComparison.Ordinal);
        Assert.DoesNotContain("AggregateException", together.Errors, StringComparison.Ordinal);
    }

    [Fact]
    public void An_action_together_that_the_vocabulary_does_not_have_fails_with_the_plain_message()
    {
        var talk = Talk(
            Start,
            """{"together":{"actions":[{"goFirst":{"who":"Ann"}},"dance"],"thorough":false}}""");

        Assert.Equal(1, talk.ExitCode);
        Assert.EndsWith("This driver's vocabulary has no action 'dance'.", talk.Errors.TrimEnd(), StringComparison.Ordinal);
    }

    [Fact]
    public void Many_announcements_at_once_all_arrive()
    {
        var actions = string.Join(',', Enumerable.Range(0, 16).Select(index => "{\"goFirst\":{\"who\":\"guest " + index + "\"}}"));
        var talk = Talk(Start, "{\"together\":{\"actions\":[" + actions + "],\"thorough\":false}}");

        Assert.Equal("", talk.Errors);
        var answer = System.Text.Json.Nodes.JsonNode.Parse(talk.Answers[1])!["performedTogether"]!;
        Assert.Equal(
            Enumerable.Range(0, 16).Select(index => $"hello guest {index}"),
            answer["returned"]!.AsArray().Select(one => one!.GetValue<string>()));
        Assert.Equal(
            Enumerable.Range(0, 16).Select(index => $"guest {index} is here").Order(StringComparer.Ordinal),
            answer["announced"]!.AsArray().Select(one => one!.GetValue<string>()).Order(StringComparer.Ordinal));
    }

    private sealed record Conversation(int ExitCode, string[] Answers, string Errors);

    private static Conversation Talk(params string[] requests)
    {
        using var input = new StringReader(string.Join('\n', requests));
        using var output = new StringWriter();
        using var errors = new StringWriter();
        var exitCode = DriverHost.Serve("42", Built.Value, input, output, errors);
        return new(exitCode, output.ToString().Split('\n', StringSplitOptions.RemoveEmptyEntries | StringSplitOptions.TrimEntries), errors.ToString());
    }

    /// <summary>
    /// Compiles the code generated for a vocabulary with a driver written for it, and finds the way
    /// to start it: the driver's <c>Demo.Driver.Entry.Start</c>.
    /// </summary>
    internal static Func<Run, ISession> Build(string vocabulary, string driver, string? bits = null)
    {
        var options = new CSharpParseOptions(LanguageVersion.Preview);
        var references = ((string)AppContext.GetData("TRUSTED_PLATFORM_ASSEMBLIES")!)
            .Split(Path.PathSeparator)
            .Append(typeof(Wire).Assembly.Location)
            .Distinct(StringComparer.OrdinalIgnoreCase)
            .Select(path => MetadataReference.CreateFromFile(path));
        var compilation = CSharpCompilation.Create(
            "Demo.Driver",
            [
                CSharpSyntaxTree.ParseText(GeneratorTests.Generated(vocabulary, bits: bits), options),
                CSharpSyntaxTree.ParseText(driver, options),
            ],
            references,
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, nullableContextOptions: NullableContextOptions.Enable));

        using var built = new MemoryStream();
        var result = compilation.Emit(built);
        Assert.Empty(result.Diagnostics.Where(diagnostic => diagnostic.Severity >= DiagnosticSeverity.Warning));

        var start = Assembly.Load(built.ToArray()).GetType("Demo.Driver.Entry", throwOnError: true)!.GetMethod("Start")!;
        return start.CreateDelegate<Func<Run, ISession>>();
    }
}
