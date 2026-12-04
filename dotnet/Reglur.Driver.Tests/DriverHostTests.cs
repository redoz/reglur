using System.Text.Json.Nodes;
using Xunit;

namespace Reglur.Driver.Tests;

public sealed class DriverHostTests
{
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

    private static Conversation Talk(string? fingerprint, Func<ISession> start, params string[] requests)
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
        var talk = Talk("abc", () => new Echo(), """{"hello":{"protocol":1,"fingerprint":"other"}}""", "\"stop\"");

        Assert.Equal(0, talk.ExitCode);
        Assert.Equal(["""{"hello":{"protocol":1,"fingerprint":"abc"}}"""], talk.Answers);
    }

    [Fact]
    public void A_driver_that_knows_no_fingerprint_says_null()
    {
        var talk = Talk(null, () => new Echo(), """{"hello":{"protocol":1,"fingerprint":"x"}}""");

        Assert.Equal(["""{"hello":{"protocol":1,"fingerprint":null}}"""], talk.Answers);
    }

    [Fact]
    public void Every_start_gets_a_fresh_session()
    {
        var sessions = new List<Echo>();
        var talk = Talk(
            "f",
            () =>
            {
                sessions.Add(new Echo());
                return sessions[^1];
            },
            "\"start\"",
            """{"perform":{"action":"cancel","thorough":true}}""",
            "\"start\"",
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
    public void Stop_is_not_answered_and_ends_with_0()
    {
        var talk = Talk("f", () => new Echo(), "\"start\"", "\"stop\"", "\"start\"");

        Assert.Equal(0, talk.ExitCode);
        Assert.Equal(["\"started\""], talk.Answers);
    }

    [Fact]
    public void The_end_of_the_input_ends_with_0()
    {
        Assert.Equal(0, Talk("f", () => new Echo(), "\"start\"").ExitCode);
    }

    [Fact]
    public void An_action_before_the_first_start_fails_without_an_answer()
    {
        var talk = Talk("f", () => new Echo(), """{"perform":{"action":"cancel","thorough":true}}""");

        Assert.Equal(1, talk.ExitCode);
        Assert.Empty(talk.Answers);
        Assert.Contains("before the first start", talk.Errors, StringComparison.Ordinal);
    }

    [Fact]
    public void A_failure_names_the_request_and_how_far_the_scenario_had_got()
    {
        var talk = Talk(
            "f",
            () => new Failing(),
            "\"start\"",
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
        var talk = Talk("f", () => new Echo(), request);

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
            () =>
            {
                sessions.Add(new Disposable());
                return sessions[^1];
            },
            "\"start\"",
            "\"start\"",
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
