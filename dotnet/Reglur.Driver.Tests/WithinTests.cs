using System.Text.Json.Nodes;
using Xunit;

namespace Reglur.Driver.Tests;

/// <summary>
/// The time the runner gives a step, as a driver built on what the generator writes sees it: the
/// <c>Cancellation</c> it can pass on to the system under test (SUT). The generated code and a
/// small driver written here are compiled and loaded, as in <see cref="TogetherTests"/>.
/// </summary>
public sealed class WithinTests
{
    private const string Vocabulary = """
        {
          "reglur": 1,
          "rulebook": "a waiting room",
          "fingerprint": "43",
          "actions": [
            { "name": "look", "inputs": [] },
            { "name": "linger", "inputs": [] },
            { "name": "trip", "inputs": [] }
          ],
          "returned": "string",
          "announced": null,
          "observers": [
            { "name": "clock", "shownAs": "the clock", "slow": false, "view": { "ref": "Clock" } }
          ],
          "types": {
            "Clock": { "record": [
              { "name": "looks", "type": "nat" },
              { "name": "limits", "type": "nat" },
              { "name": "mine", "type": "string" } ] }
          }
        }
        """;

    /// <summary>
    /// A driver whose actions say what they can tell about <c>Cancellation</c>. <c>look</c> says
    /// it at once. <c>linger</c> waits until the time is up, as a call into a SUT that hangs
    /// would, and then gives up. The observer says how many different ones the looks so far were
    /// given, and what it is given itself. <c>Idle</c> is asked from outside, between steps.
    /// </summary>
    private const string Room = """
        using Demo.Driver.Rulebook;

        namespace Demo.Driver;

        public static class Entry
        {
            public static global::Reglur.Driver.ISession Start(global::Reglur.Driver.Run run) => new Room();
        }

        internal sealed class Room : Rulebook.Driver
        {
            private readonly System.Threading.Lock _looking = new();
            private readonly System.Collections.Generic.List<System.Threading.CancellationToken> _seen = [];
            private readonly bool _idleAtFirst;

            public Room() => _idleAtFirst = Cancellation == System.Threading.CancellationToken.None;

            public bool Idle => _idleAtFirst && Cancellation == System.Threading.CancellationToken.None;

            protected override string Look()
            {
                lock (_looking)
                {
                    _seen.Add(Cancellation);
                }

                return Describe();
            }

            protected override string Linger()
            {
                if (!Cancellation.WaitHandle.WaitOne(System.TimeSpan.FromSeconds(30)))
                {
                    throw new System.InvalidOperationException("the time was never up");
                }

                Cancellation.ThrowIfCancellationRequested();
                return "never";
            }

            protected override string Trip() => throw new System.InvalidOperationException("the floor is wet");

            protected override Clock Clock()
            {
                lock (_looking)
                {
                    return new(_seen.Count, System.Linq.Enumerable.Count(System.Linq.Enumerable.Distinct(_seen)), Describe());
                }
            }

            private string Describe() =>
                !Cancellation.CanBeCanceled ? "no limit" : Cancellation.IsCancellationRequested ? "time is up" : "time is left";
        }
        """;

    private const string Start = """{"start":{"scenario":"a long wait","run":"k7f3q2-014"}}""";

    private static readonly Lazy<Func<Run, ISession>> Built = new(() => TogetherTests.Build(Vocabulary, Room));

    private static readonly JsonNode Look = JsonValue.Create("look");

    [Fact]
    public void An_action_and_the_observers_after_it_are_given_the_limit_of_their_step()
    {
        var talk = Talk(Start, """{"perform":{"action":"look","thorough":false,"within":60000}}""", "\"stop\"");

        Assert.Equal("", talk.Errors);
        Assert.Equal(
            """{"performed":{"returned":"time is left","announced":[],"sightings":[{"observer":"the clock","view":{"looks":1,"limits":1,"mine":"time is left"}}]}}""",
            talk.Answers[1]);
    }

    [Fact]
    public void Without_a_limit_what_the_driver_is_given_is_never_cancelled()
    {
        var talk = Talk(Start, """{"perform":{"action":"look","thorough":false}}""", "\"stop\"");

        Assert.Equal("", talk.Errors);
        Assert.Contains("\"returned\":\"no limit\"", talk.Answers[1], StringComparison.Ordinal);
        Assert.Contains("\"mine\":\"no limit\"", talk.Answers[1], StringComparison.Ordinal);
    }

    [Fact]
    public void Actions_taken_together_are_all_given_the_same_one()
    {
        var talk = Talk(
            Start,
            """{"together":{"actions":["look","look","look","look"],"thorough":false,"within":60000}}""",
            "\"stop\"");

        Assert.Equal("", talk.Errors);
        Assert.Equal(
            """{"performedTogether":{"returned":["time is left","time is left","time is left","time is left"],"announced":[],"sightings":[{"observer":"the clock","view":{"looks":4,"limits":1,"mine":"time is left"}}]}}""",
            talk.Answers[1]);
    }

    [Fact]
    public void The_one_given_to_the_session_is_the_one_the_driver_sees()
    {
        var session = Built.Value(new Run("k7f3q2-014", "a long wait"));
        var up = new CancellationToken(canceled: true);

        var alone = session.Perform(Look, thorough: false, up);
        var together = session.PerformTogether([Look, Look], thorough: false, up);

        Assert.Equal("time is up", alone["returned"]!.GetValue<string>());
        Assert.Equal(["time is up", "time is up"], together["returned"]!.AsArray().Select(one => one!.GetValue<string>()));
        Assert.Equal(
            """[{"observer":"the clock","view":{"looks":3,"limits":1,"mine":"time is up"}}]""",
            together["sightings"]!.ToJsonString());
    }

    [Fact]
    public void Each_step_has_a_limit_of_its_own()
    {
        var talk = Talk(
            Start,
            """{"perform":{"action":"look","thorough":false,"within":60000}}""",
            """{"perform":{"action":"look","thorough":false,"within":60000}}""",
            "\"stop\"");

        Assert.Equal("", talk.Errors);
        Assert.Contains("\"looks\":2,\"limits\":2", talk.Answers[2], StringComparison.Ordinal);
    }

    [Fact]
    public void Outside_a_step_there_is_nothing_to_cancel()
    {
        var session = Built.Value(new Run("k7f3q2-014", "a long wait"));
        using var limit = new CancellationTokenSource();
        Assert.True(Idle(session), "Before the first step, Cancellation must be None.");

        session.Perform(Look, thorough: false, limit.Token);
        Assert.True(Idle(session), "After a step, Cancellation must be None again.");

        session.PerformTogether([Look, Look], thorough: false, limit.Token);
        Assert.True(Idle(session), "After steps taken together, Cancellation must be None again.");

        Assert.Throws<InvalidOperationException>(() => session.Perform(JsonValue.Create("trip"), thorough: false, limit.Token));
        Assert.True(Idle(session), "After a step that failed, Cancellation must be None again.");

        Assert.Throws<InvalidOperationException>(
            () => session.PerformTogether([Look, JsonValue.Create("trip")], thorough: false, limit.Token));
        Assert.True(Idle(session), "After steps together of which one failed, Cancellation must be None again.");
    }

    [Fact]
    public void An_action_that_passes_the_limit_on_gives_up_when_the_time_is_up()
    {
        const string Request = """{"perform":{"action":"linger","thorough":false,"within":50}}""";
        var talk = Talk(Start, """{"perform":{"action":"look","thorough":false,"within":60000}}""", Request);

        Assert.Equal(1, talk.ExitCode);
        Assert.Equal(2, talk.Answers.Length);
        Assert.Equal(
            [
                "The driver gave up: the step took longer than the 50 milliseconds it was given.",
                $"It was answering (action 2 since the last start): {Request}",
            ],
            talk.Errors.Split('\n', StringSplitOptions.RemoveEmptyEntries | StringSplitOptions.TrimEntries));
    }

    [Fact]
    public void One_of_several_actions_together_giving_up_is_the_driver_giving_up()
    {
        var talk = Talk(Start, """{"together":{"actions":["look","linger","linger"],"thorough":false,"within":50}}""");

        Assert.Equal(1, talk.ExitCode);
        Assert.Equal(["\"started\""], talk.Answers);
        Assert.StartsWith(
            "The driver gave up: the step took longer than the 50 milliseconds it was given.", talk.Errors, StringComparison.Ordinal);
    }

    /// <summary>Whether the driver's <c>Cancellation</c> is <c>None</c>, now and when it was made.</summary>
    private static bool Idle(ISession session) =>
        (bool)session.GetType().GetProperty("Idle")!.GetValue(session)!;

    private sealed record Conversation(int ExitCode, string[] Answers, string Errors);

    private static Conversation Talk(params string[] requests)
    {
        using var input = new StringReader(string.Join('\n', requests));
        using var output = new StringWriter();
        using var errors = new StringWriter();
        var exitCode = DriverHost.Serve("43", Built.Value, input, output, errors);
        return new(exitCode, output.ToString().Split('\n', StringSplitOptions.RemoveEmptyEntries | StringSplitOptions.TrimEntries), errors.ToString());
    }
}
