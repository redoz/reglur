using System.Text.Json.Nodes;
using Xunit;

namespace Reglur.Driver.Tests;

public sealed class DriverHostTests
{
    /// <summary>The runner's request to start a run of a scenario.</summary>
    private const string Start = """{"start":{"scenario":"someone else gets there first","run":"k7f3q2-014"}}""";

    /// <summary>A session that hands every action straight back, and counts how often it was asked.</summary>
    private sealed class Echo : ISession
    {
        public int Performed { get; private set; }

        public JsonObject Perform(JsonNode action, bool thorough)
        {
            Performed++;
            return new JsonObject { ["returned"] = action.DeepClone(), ["thorough"] = thorough };
        }
    }

    private sealed record Conversation(int ExitCode, string[] Answers, string Errors);

    private static Conversation Talk(string? fingerprint, Func<Run, ISession> start, params string[] requests)
    {
        using var input = new StringReader(string.Join('\n', requests));
        using var output = new StringWriter();
        using var errors = new StringWriter();
        var exitCode = DriverHost.Serve(fingerprint, start, input, output, errors);
        return new(exitCode, output.ToString().Split('\n', StringSplitOptions.RemoveEmptyEntries | StringSplitOptions.TrimEntries), errors.ToString());
    }

    [Fact]
    public void Greets_with_its_protocol_and_its_fingerprint()
    {
        var talk = Talk("abc", _ => new Echo(), """{"hello":{"protocol":2,"fingerprint":"other"}}""", "\"stop\"");

        Assert.Equal(0, talk.ExitCode);
        Assert.Equal(["""{"hello":{"protocol":2,"fingerprint":"abc"}}"""], talk.Answers);
    }

    [Fact]
    public void Speaks_protocol_2()
    {
        Assert.Equal(2, DriverHost.Protocol);
    }

    [Fact]
    public void A_driver_that_knows_no_fingerprint_says_null()
    {
        var talk = Talk(null, _ => new Echo(), """{"hello":{"protocol":2,"fingerprint":"x"}}""");

        Assert.Equal(["""{"hello":{"protocol":2,"fingerprint":null}}"""], talk.Answers);
    }

    [Fact]
    public void Every_start_gets_a_fresh_session()
    {
        var sessions = new List<Echo>();
        var talk = Talk(
            "f",
            _ =>
            {
                sessions.Add(new Echo());
                return sessions[^1];
            },
            Start,
            """{"perform":{"action":"cancel","thorough":true}}""",
            Start,
            """{"perform":{"action":{"select":{"slot":1}},"thorough":false}}""",
            """{"perform":{"action":"cancel","thorough":false}}""",
            "\"stop\"");

        Assert.Equal(0, talk.ExitCode);
        Assert.Equal([1, 2], sessions.Select(session => session.Performed));
        Assert.Equal(
            [
                "\"started\"",
                """{"performed":{"returned":"cancel","thorough":true}}""",
                "\"started\"",
                """{"performed":{"returned":{"select":{"slot":1}},"thorough":false}}""",
                """{"performed":{"returned":"cancel","thorough":false}}""",
            ],
            talk.Answers);
    }

    [Fact]
    public void A_start_hands_over_the_run_and_its_scenario()
    {
        var runs = new List<Run>();
        var talk = Talk(
            "f",
            run =>
            {
                runs.Add(run);
                return new Echo();
            },
            Start,
            """{"start":{"scenario":"a quiet day","run":"k7f3q2-015"}}""",
            "\"stop\"");

        Assert.Equal(0, talk.ExitCode);
        Assert.Equal(["\"started\"", "\"started\""], talk.Answers);
        Assert.Equal(["k7f3q2-014", "k7f3q2-015"], runs.Select(run => run.Id));
        Assert.Equal(["someone else gets there first", "a quiet day"], runs.Select(run => run.Scenario));
    }

    [Fact]
    public void A_bare_start_is_refused()
    {
        var started = 0;
        var talk = Talk(
            "f",
            _ =>
            {
                started++;
                return new Echo();
            },
            "\"start\"");

        Assert.Equal(1, talk.ExitCode);
        Assert.Empty(talk.Answers);
        Assert.Contains("Unknown request 'start'", talk.Errors, StringComparison.Ordinal);
        Assert.Equal(0, started);
    }

    [Theory]
    [InlineData("""{"start":{"scenario":"a quiet day"}}""", "'run'")]
    [InlineData("""{"start":{"run":"k7f3q2-014"}}""", "'scenario'")]
    [InlineData("""{"start":{"scenario":"a quiet day","run":14}}""", "Expected text")]
    public void A_start_without_a_run_or_a_scenario_fails(string request, string why)
    {
        var talk = Talk("f", _ => new Echo(), request);

        Assert.Equal(1, talk.ExitCode);
        Assert.Empty(talk.Answers);
        Assert.Contains(why, talk.Errors, StringComparison.Ordinal);
    }

    [Fact]
    public void Stop_is_not_answered_and_ends_with_0()
    {
        var talk = Talk("f", _ => new Echo(), Start, "\"stop\"", Start);

        Assert.Equal(0, talk.ExitCode);
        Assert.Equal(["\"started\""], talk.Answers);
    }

    [Fact]
    public void The_end_of_the_input_ends_with_0()
    {
        Assert.Equal(0, Talk("f", _ => new Echo(), Start).ExitCode);
    }

    [Fact]
    public void An_action_before_the_first_start_fails_without_an_answer()
    {
        var talk = Talk("f", _ => new Echo(), """{"perform":{"action":"cancel","thorough":true}}""");

        Assert.Equal(1, talk.ExitCode);
        Assert.Empty(talk.Answers);
        Assert.Contains("before the first start", talk.Errors, StringComparison.Ordinal);
    }

    [Fact]
    public void A_failure_names_the_request_and_how_far_the_scenario_had_got()
    {
        var talk = Talk(
            "f",
            _ => new Failing(),
            Start,
            """{"perform":{"action":"cancel","thorough":true}}""");

        Assert.Equal(1, talk.ExitCode);
        Assert.Equal(["\"started\""], talk.Answers);
        Assert.Contains("""{"perform":{"action":"cancel","thorough":true}}""", talk.Errors, StringComparison.Ordinal);
        Assert.Contains("action 1 since the last start", talk.Errors, StringComparison.Ordinal);
        Assert.Contains("the machine is on fire", talk.Errors, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData("not json")]
    [InlineData("\"dance\"")]
    [InlineData("""{"sing":1}""")]
    [InlineData("null")]
    public void A_request_it_does_not_understand_fails(string request)
    {
        var talk = Talk("f", _ => new Echo(), request);

        Assert.Equal(1, talk.ExitCode);
        Assert.Empty(talk.Answers);
        Assert.NotEmpty(talk.Errors);
    }

    [Fact]
    public void A_session_that_can_be_disposed_is_disposed_when_the_next_one_starts_and_at_the_end()
    {
        var sessions = new List<Disposable>();
        Talk(
            "f",
            _ =>
            {
                sessions.Add(new Disposable());
                return sessions[^1];
            },
            Start,
            Start,
            "\"stop\"");

        Assert.Equal([true, true], sessions.Select(session => session.Disposed));
    }

    private sealed class Failing : ISession
    {
        public JsonObject Perform(JsonNode action, bool thorough) =>
            throw new InvalidOperationException("the machine is on fire");
    }

    private sealed class Disposable : ISession, IDisposable
    {
        public bool Disposed { get; private set; }

        public JsonObject Perform(JsonNode action, bool thorough) => [];

        public void Dispose() => Disposed = true;
    }
}
