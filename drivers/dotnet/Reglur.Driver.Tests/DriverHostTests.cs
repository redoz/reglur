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

        public JsonObject Perform(JsonNode action, bool thorough, CancellationToken cancellation)
        {
            Performed++;
            return new JsonObject { ["returned"] = action.DeepClone(), ["thorough"] = thorough };
        }

        public JsonObject PerformTogether(IReadOnlyList<JsonNode> actions, bool thorough, CancellationToken cancellation)
        {
            Performed++;
            return new JsonObject
            {
                ["returned"] = new JsonArray([.. actions.Select(action => action.DeepClone())]),
                ["thorough"] = thorough,
            };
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

    [Fact]
    public void Actions_to_carry_out_together_are_handed_over_in_the_order_listed()
    {
        var talk = Talk(
            "f",
            _ => new Echo(),
            Start,
            """{"together":{"actions":[{"select":{"slot":1}},"cancel","refill"],"thorough":true}}""",
            """{"together":{"actions":["cancel","cancel"],"thorough":false}}""",
            "\"stop\"");

        Assert.Equal(0, talk.ExitCode);
        Assert.Equal(
            [
                "\"started\"",
                """{"performedTogether":{"returned":[{"select":{"slot":1}},"cancel","refill"],"thorough":true}}""",
                """{"performedTogether":{"returned":["cancel","cancel"],"thorough":false}}""",
            ],
            talk.Answers);
    }

    [Fact]
    public void Actions_together_before_the_first_start_fail_without_an_answer()
    {
        var talk = Talk("f", _ => new Echo(), """{"together":{"actions":["cancel","cancel"],"thorough":true}}""");

        Assert.Equal(1, talk.ExitCode);
        Assert.Empty(talk.Answers);
        Assert.Contains("before the first start", talk.Errors, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData("""{"together":{"thorough":true}}""", "lists no actions")]
    [InlineData("""{"together":{"actions":"cancel","thorough":true}}""", "lists no actions")]
    [InlineData("""{"together":{"actions":[],"thorough":true}}""", "at least two, and the request lists 0")]
    [InlineData("""{"together":{"actions":["cancel"],"thorough":true}}""", "at least two, and the request lists 1")]
    [InlineData("""{"together":{"actions":["cancel",null],"thorough":true}}""", "is null")]
    [InlineData("""{"together":{"actions":["cancel","cancel"]}}""", "Expected true or false")]
    public void Actions_together_that_are_not_at_least_two_actions_fail(string request, string why)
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
            request);

        Assert.Equal(1, talk.ExitCode);
        Assert.Equal(["\"started\""], talk.Answers);
        Assert.Contains(why, talk.Errors, StringComparison.Ordinal);
        Assert.Equal(0, Assert.Single(sessions).Performed);
    }

    [Fact]
    public void Actions_together_count_as_one_more_action_when_a_failure_says_how_far_it_had_got()
    {
        var failing = false;
        var talk = Talk(
            "f",
            _ => (failing = !failing) ? new Echo() : new Failing(),
            Start,
            """{"together":{"actions":["cancel","cancel"],"thorough":true}}""",
            Start,
            """{"together":{"actions":["cancel","cancel"],"thorough":true}}""");

        Assert.Equal(1, talk.ExitCode);
        Assert.Equal(3, talk.Answers.Length);
        Assert.Contains("""{"together":{"actions":["cancel","cancel"],"thorough":true}}""", talk.Errors, StringComparison.Ordinal);
        Assert.Contains("action 1 since the last start", talk.Errors, StringComparison.Ordinal);
        Assert.Contains("the machine is on fire", talk.Errors, StringComparison.Ordinal);
    }

    [Fact]
    public void Actions_alone_and_together_are_counted_in_one_row()
    {
        var talk = Talk(
            "f",
            _ => new Echo(),
            Start,
            """{"perform":{"action":"cancel","thorough":true}}""",
            """{"together":{"actions":["cancel","cancel"],"thorough":true}}""",
            """{"together":{"actions":["cancel"],"thorough":true}}""");

        Assert.Equal(1, talk.ExitCode);
        Assert.Contains("action 3 since the last start", talk.Errors, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData("""{"perform":{"action":"cancel","thorough":true,"within":60000}}""")]
    [InlineData("""{"together":{"actions":["cancel","cancel"],"thorough":true,"within":60000}}""")]
    public void A_limit_becomes_a_token_that_is_not_yet_cancelled_when_the_step_starts(string request)
    {
        var watching = new Watching();
        var talk = Talk("f", _ => watching, Start, request, "\"stop\"");

        Assert.Equal("", talk.Errors);
        Assert.Equal(0, talk.ExitCode);
        Assert.Contains("""{"canBeCancelled":true,"cancelled":false}""", talk.Answers[1], StringComparison.Ordinal);
    }

    [Theory]
    [InlineData("""{"perform":{"action":"cancel","thorough":true}}""")]
    [InlineData("""{"together":{"actions":["cancel","cancel"],"thorough":true}}""")]
    public void Without_a_limit_the_token_is_never_cancelled(string request)
    {
        var watching = new Watching();
        var talk = Talk("f", _ => watching, Start, request, "\"stop\"");

        Assert.Equal("", talk.Errors);
        Assert.Contains("""{"canBeCancelled":false,"cancelled":false}""", talk.Answers[1], StringComparison.Ordinal);
        Assert.Equal(CancellationToken.None, Assert.Single(watching.Given));
    }

    [Fact]
    public void A_limit_of_0_is_one_that_is_up_at_once()
    {
        var talk = Talk(
            "f", _ => new Watching(), Start, """{"perform":{"action":"cancel","thorough":true,"within":0}}""", "\"stop\"");

        Assert.Equal("", talk.Errors);
        Assert.Contains("""{"canBeCancelled":true,"cancelled":true}""", talk.Answers[1], StringComparison.Ordinal);
    }

    [Fact]
    public void Every_step_has_a_limit_of_its_own_and_it_is_thrown_away_after_the_step()
    {
        var watching = new Watching();
        var talk = Talk(
            "f",
            _ => watching,
            Start,
            """{"perform":{"action":"cancel","thorough":true,"within":60000}}""",
            """{"together":{"actions":["cancel","cancel"],"thorough":true,"within":60000}}""",
            "\"stop\"");

        Assert.Equal("", talk.Errors);
        Assert.Equal(2, watching.Given.Distinct().Count());
        Assert.All(watching.Given, given => Assert.Throws<ObjectDisposedException>(() => given.WaitHandle));
    }

    [Theory]
    [InlineData("-1")]
    [InlineData("1.5")]
    [InlineData("\"5000\"")]
    [InlineData("true")]
    [InlineData("null")]
    [InlineData("[5000]")]
    public void A_limit_that_is_not_a_whole_number_of_milliseconds_is_refused(string within)
    {
        foreach (var request in new[]
        {
            """{"perform":{"action":"cancel","thorough":true,"within":""" + within + "}}",
            """{"together":{"actions":["cancel","cancel"],"thorough":true,"within":""" + within + "}}",
        })
        {
            var watching = new Watching();
            var talk = Talk("f", _ => watching, Start, request);

            Assert.Equal(1, talk.ExitCode);
            Assert.Equal(["\"started\""], talk.Answers);
            Assert.Contains(
                $"Expected \"within\" to be a whole number of milliseconds that is 0 or more, got {within}.",
                talk.Errors,
                StringComparison.Ordinal);
            Assert.Empty(watching.Given);
        }
    }

    [Theory]
    [InlineData("""{"perform":{"action":"cancel","thorough":true,"within":50}}""")]
    [InlineData("""{"together":{"actions":["cancel","cancel"],"thorough":true,"within":50}}""")]
    public void A_step_that_is_cancelled_when_its_time_is_up_is_the_driver_giving_up(string request)
    {
        var talk = Talk(
            "f",
            _ => new Lingering(cancellation => new OperationCanceledException(cancellation)),
            Start,
            request);

        Assert.Equal(1, talk.ExitCode);
        Assert.Equal(["\"started\""], talk.Answers);
        Assert.Equal(
            [
                "The driver gave up: the step took longer than the 50 milliseconds it was given.",
                $"It was answering (action 1 since the last start): {request}",
            ],
            talk.Errors.Split('\n', StringSplitOptions.RemoveEmptyEntries | StringSplitOptions.TrimEntries));
    }

    [Fact]
    public void A_cancellation_the_SUT_reports_in_its_own_way_once_the_time_is_up_is_giving_up_too()
    {
        var talk = Talk(
            "f",
            _ => new Lingering(_ => new TaskCanceledException("the request was cancelled")),
            Start,
            """{"perform":{"action":"cancel","thorough":true,"within":1}}""");

        Assert.Equal(1, talk.ExitCode);
        Assert.StartsWith(
            "The driver gave up: the step took longer than the 1 millisecond it was given.", talk.Errors, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData("""{"perform":{"action":"cancel","thorough":true,"within":60000}}""")]
    [InlineData("""{"perform":{"action":"cancel","thorough":true}}""")]
    [InlineData("""{"together":{"actions":["cancel","cancel"],"thorough":true,"within":60000}}""")]
    public void A_cancellation_that_is_not_the_time_being_up_is_an_ordinary_failure(string request)
    {
        var talk = Talk("f", _ => new HangingUp(), Start, request);

        Assert.Equal(1, talk.ExitCode);
        Assert.Equal(["\"started\""], talk.Answers);
        Assert.DoesNotContain("gave up", talk.Errors, StringComparison.Ordinal);
        Assert.StartsWith(
            $"The driver failed while answering (action 1 since the last start): {request}", talk.Errors, StringComparison.Ordinal);
        Assert.Contains("System.OperationCanceledException: the SUT hung up", talk.Errors, StringComparison.Ordinal);
    }

    [Fact]
    public void Another_failure_after_the_time_is_up_is_an_ordinary_failure()
    {
        var talk = Talk(
            "f",
            _ => new Lingering(_ => new InvalidOperationException("the machine is on fire")),
            Start,
            """{"perform":{"action":"cancel","thorough":true,"within":50}}""");

        Assert.Equal(1, talk.ExitCode);
        Assert.DoesNotContain("gave up", talk.Errors, StringComparison.Ordinal);
        Assert.Contains("System.InvalidOperationException: the machine is on fire", talk.Errors, StringComparison.Ordinal);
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
        public JsonObject Perform(JsonNode action, bool thorough, CancellationToken cancellation) =>
            throw new InvalidOperationException("the machine is on fire");

        public JsonObject PerformTogether(IReadOnlyList<JsonNode> actions, bool thorough, CancellationToken cancellation) =>
            throw new InvalidOperationException("the machine is on fire");
    }

    /// <summary>A session that says what it can tell about the token it was given, and keeps it.</summary>
    private sealed class Watching : ISession
    {
        public List<CancellationToken> Given { get; } = [];

        public JsonObject Perform(JsonNode action, bool thorough, CancellationToken cancellation)
        {
            Given.Add(cancellation);
            return new JsonObject
            {
                ["canBeCancelled"] = cancellation.CanBeCanceled,
                ["cancelled"] = cancellation.IsCancellationRequested,
            };
        }

        public JsonObject PerformTogether(IReadOnlyList<JsonNode> actions, bool thorough, CancellationToken cancellation) =>
            Perform(actions[0], thorough, cancellation);
    }

    /// <summary>A session that waits until its time is up, as a call into a SUT that hangs would, and then fails.</summary>
    private sealed class Lingering(Func<CancellationToken, Exception> failure) : ISession
    {
        public JsonObject Perform(JsonNode action, bool thorough, CancellationToken cancellation) =>
            cancellation.WaitHandle.WaitOne(TimeSpan.FromSeconds(30))
                ? throw failure(cancellation)
                : throw new InvalidOperationException("the time was never up");

        public JsonObject PerformTogether(IReadOnlyList<JsonNode> actions, bool thorough, CancellationToken cancellation) =>
            Perform(actions[0], thorough, cancellation);
    }

    /// <summary>A session whose SUT cancels for a reason of its own, whatever time is left.</summary>
    private sealed class HangingUp : ISession
    {
        public JsonObject Perform(JsonNode action, bool thorough, CancellationToken cancellation) =>
            throw new OperationCanceledException("the SUT hung up");

        public JsonObject PerformTogether(IReadOnlyList<JsonNode> actions, bool thorough, CancellationToken cancellation) =>
            throw new OperationCanceledException("the SUT hung up");
    }

    private sealed class Disposable : ISession, IDisposable
    {
        public bool Disposed { get; private set; }

        public JsonObject Perform(JsonNode action, bool thorough, CancellationToken cancellation) => [];

        public JsonObject PerformTogether(IReadOnlyList<JsonNode> actions, bool thorough, CancellationToken cancellation) => [];

        public void Dispose() => Disposed = true;
    }
}
