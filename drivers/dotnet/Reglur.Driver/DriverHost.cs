using System.Text;
using System.Text.Json;
using System.Text.Json.Nodes;

namespace Reglur.Driver;

/// <summary>
/// One freshly started system under test (SUT), as the host talks to it. The code generated from a
/// rulebook's vocabulary implements this; a driver's author does not.
/// </summary>
public interface ISession
{
    /// <summary>
    /// Carry out one action and report: what it handed back, what was announced, and what each
    /// observer sees. Slow observers are left out unless <paramref name="thorough"/> is set.
    /// </summary>
    /// <param name="action">The action, as the runner sent it.</param>
    /// <param name="thorough">Whether to ask the slow observers too.</param>
    /// <param name="cancellation">
    /// Cancelled when the time the runner gave this step is up. Never cancelled if the runner set
    /// no limit. Pass it on to calls into the SUT that may block, and let the
    /// <see cref="OperationCanceledException"/> out: the host then says that the driver gave up.
    /// </param>
    JsonObject Perform(JsonNode action, bool thorough, CancellationToken cancellation);

    /// <summary>
    /// Carry out several actions at the same moment, wait for all of them, and report: what each
    /// handed back, in the order the actions are listed here and not the order they finished in,
    /// what was announced while they ran, and what each observer sees once all have finished. Slow
    /// observers are left out unless <paramref name="thorough"/> is set.
    /// </summary>
    /// <remarks>
    /// For a driver's author this means that the methods for actions may be called from several
    /// threads at the same time when a scenario takes steps together. A driver that keeps state of
    /// its own must guard it. A driver whose SUT cannot be used from several threads at once should
    /// not be given such scenarios.
    /// </remarks>
    /// <param name="actions">At least two actions, each as it would be given to <see cref="Perform"/>.</param>
    /// <param name="thorough">Whether to ask the slow observers too.</param>
    /// <param name="cancellation">
    /// Cancelled when the time the runner gave this step is up, as for <see cref="Perform"/>. The
    /// limit is for the whole step, so every action is given this same token.
    /// </param>
    JsonObject PerformTogether(IReadOnlyList<JsonNode> actions, bool thorough, CancellationToken cancellation);
}

/// <summary>
/// The driver's side of the conversation with the runner. Requests arrive on standard input and
/// answers leave on standard output, one line of JSON each. docs/vocabulary.md describes it.
/// </summary>
public static class DriverHost
{
    /// <summary>The version of the conversation this host speaks.</summary>
    public const int Protocol = 2;

    /// <summary>
    /// Answer the runner until it says stop. Returns the process's exit code: 0 after a stop, and
    /// 1 after a failure, which is described on standard error.
    /// </summary>
    /// <param name="fingerprint">The fingerprint of the vocabulary this driver was built from.</param>
    /// <param name="start">
    /// Starts a fresh SUT. Called once for each run of a scenario, with the run the runner sent.
    /// </param>
    public static int Serve(string? fingerprint, Func<Run, ISession> start)
    {
        var utf8 = new UTF8Encoding(encoderShouldEmitUTF8Identifier: false, throwOnInvalidBytes: true);
        using var requests = new StreamReader(Console.OpenStandardInput(), utf8, detectEncodingFromByteOrderMarks: false);
        using var answers = new StreamWriter(Console.OpenStandardOutput(), utf8);
        var inventory = Environment.GetEnvironmentVariable("REGLUR_PROBE_INVENTORY");
        using var reports = string.IsNullOrEmpty(inventory) ? null : new ProbeReports();
        using var reached = new Reached(reports: reports);
        var result = Serve(fingerprint, start, requests, answers, Console.Error, reached);
        reports?.WriteInventory(inventory!, reached);
        return result;
    }

    /// <summary>
    /// In a child process, dispose this scope before exit to contribute its probes to the next
    /// completed step. Does nothing unless its parent driver requested a probe inventory.
    /// </summary>
    public static IDisposable? CaptureChildProbes() =>
        Environment.GetEnvironmentVariable(ProbeReports.DirectoryVariable) is { Length: > 0 } directory
            ? new ProbeReports.Child(directory)
            : null;

    /// <summary>
    /// The same, over any reader and writers. For tests. Its answers never have a "reached": that
    /// would be whatever any code in the test's process reached, and differ from one run of the
    /// tests to the next.
    /// </summary>
    public static int Serve(
        string? fingerprint, Func<Run, ISession> start, TextReader requests, TextWriter answers, TextWriter errors) =>
        Serve(fingerprint, start, requests, answers, errors, reached: null);

    /// <summary>
    /// The same, and with every step's answer goes "reached": the places in the SUT's code that
    /// <paramref name="reached"/> says were executed for the first time. They are asked for once
    /// the session has carried out the step, so they cover the action and the observers asked
    /// after it. What starting the SUT reached is asked for then too, so it goes with the first
    /// step after the start. Nothing is added when there is nothing new, which is always so for a
    /// SUT without probes.
    /// </summary>
    internal static int Serve(
        string? fingerprint,
        Func<Run, ISession> start,
        TextReader requests,
        TextWriter answers,
        TextWriter errors,
        Reached? reached)
    {
        ArgumentNullException.ThrowIfNull(start);
        ArgumentNullException.ThrowIfNull(requests);
        ArgumentNullException.ThrowIfNull(answers);
        ArgumentNullException.ThrowIfNull(errors);

        ISession? session = null;
        var performed = 0;
        try
        {
            while (requests.ReadLine() is { } line)
            {
                JsonNode? answer;

                // The time the runner gave this step, if it gave one, and what is cancelled when it is up.
                long? within = null;
                CancellationTokenSource? limit = null;
                try
                {
                    var request = ReadRequest(line);
                    if (request is JsonValue word)
                    {
                        switch (Wire.Text(word))
                        {
                            case "stop":
                                return 0;
                            case var other:
                                throw new DriverException($"Unknown request '{other}'.");
                        }
                    }
                    else if (request["hello"] is not null)
                    {
                        answer = new JsonObject
                        {
                            ["hello"] = new JsonObject { ["protocol"] = Protocol, ["fingerprint"] = fingerprint },
                        };
                    }
                    else if (request["start"] is { } begin)
                    {
                        var run = new Run(
                            id: Wire.Text(Wire.Field(begin, "run")),
                            scenario: Wire.Text(Wire.Field(begin, "scenario")));
                        (session as IDisposable)?.Dispose();
                        session = null;
                        performed = 0;
                        session = start(run);
                        answer = JsonValue.Create("started");
                    }
                    else if (request["perform"] is { } perform)
                    {
                        var running = session ?? throw new DriverException("An action arrived before the first start.");
                        performed++;
                        var action = perform["action"] ?? throw new DriverException("The request names no action.");
                        var thorough = Wire.Flag(perform["thorough"]);
                        within = Within(perform);
                        limit = Limit(within);
                        answer = new JsonObject
                        {
                            ["performed"] = WithReached(
                                running.Perform(action, thorough, limit?.Token ?? CancellationToken.None), reached),
                        };
                    }
                    else if (request["together"] is { } together)
                    {
                        var running = session ?? throw new DriverException("An action arrived before the first start.");
                        performed++;
                        var listed = together["actions"] as JsonArray
                            ?? throw new DriverException("The request lists no actions to carry out together.");
                        if (listed.Count < 2)
                        {
                            throw new DriverException(
                                $"Actions carried out together must be at least two, and the request lists {listed.Count}.");
                        }

                        JsonNode[] actions =
                        [
                            .. listed.Select(action =>
                                action ?? throw new DriverException("One of the actions to carry out together is null.")),
                        ];
                        var thorough = Wire.Flag(together["thorough"]);
                        within = Within(together);
                        limit = Limit(within);
                        answer = new JsonObject
                        {
                            ["performedTogether"] = WithReached(
                                running.PerformTogether(actions, thorough, limit?.Token ?? CancellationToken.None), reached),
                        };
                    }
                    else
                    {
                        throw new DriverException("Unknown request.");
                    }
                }
                catch (Exception problem) when (problem is not OutOfMemoryException)
                {
                    var where = performed == 0 ? "" : $" (action {performed} since the last start)";

                    // Giving up is a cancellation that came out of the step once its time was up. The
                    // SUT's own code may report it with a token of its own, so the token is not compared.
                    if (problem is OperationCanceledException && limit is { IsCancellationRequested: true })
                    {
                        var milliseconds = within == 1 ? "1 millisecond" : $"{within} milliseconds";
                        errors.WriteLine($"The driver gave up: the step took longer than the {milliseconds} it was given.");
                        errors.WriteLine($"It was answering{where}: {line}");
                        return 1;
                    }

                    errors.WriteLine($"The driver failed while answering{where}: {line}");
                    errors.WriteLine(problem is DriverException or JsonException ? problem.Message : problem.ToString());
                    return 1;
                }
                finally
                {
                    limit?.Dispose();
                }

                answers.WriteLine(answer.ToJsonString());
                answers.Flush();
            }

            return 0;
        }
        catch (DecoderFallbackException problem)
        {
            errors.WriteLine($"Expected a UTF-8 request: {problem.Message}");
            return 1;
        }
        finally
        {
            (session as IDisposable)?.Dispose();
        }
    }

    private static JsonNode ReadRequest(string line)
    {
        var root = JsonElement.Parse(line, new JsonDocumentOptions { AllowDuplicateProperties = false, MaxDepth = 128 });
        Validate(root);
        return root.ValueKind switch
        {
            JsonValueKind.Object when root.GetPropertyCount() == 1 => JsonObject.Create(root)!,
            JsonValueKind.String => JsonValue.Create(root.GetString())!,
            _ => throw new DriverException("Expected exactly one request or command string."),
        };
    }

    // Validate before selecting fields: a driver must not accept malformed JSON in an unused branch.
    private static void Validate(JsonElement value, bool step = false, bool root = true)
    {
        switch (value.ValueKind)
        {
            case JsonValueKind.Object:
                foreach (var property in value.EnumerateObject())
                {
                    if (root && property.Value.ValueKind != JsonValueKind.Object)
                    {
                        throw new DriverException("Expected a request body containing named fields.");
                    }
                    if (step && property.NameEquals("within") && property.Value.ValueKind == JsonValueKind.Number &&
                        !property.Value.TryGetInt64(out _))
                    {
                        throw InvalidLimit(property.Value.GetRawText());
                    }
                    Validate(property.Value, root && (property.NameEquals("perform") || property.NameEquals("together")), root: false);
                }
                break;
            case JsonValueKind.Array:
                foreach (var item in value.EnumerateArray())
                {
                    Validate(item, root: false);
                }
                break;
            case JsonValueKind.Number when !value.TryGetInt64(out _):
                throw new DriverException("Expected a signed 64-bit integer.");
            case JsonValueKind.String:
                _ = value.GetString(); // Check escaped surrogate pairs.
                break;
        }
    }

    /// <summary>What a step's session reported, with the places newly reached added if there are any.</summary>
    private static JsonObject WithReached(JsonObject performed, Reached? reached)
    {
        if (reached?.Drain() is { } places)
        {
            performed["reached"] = places;
        }

        return performed;
    }

    /// <summary>
    /// How long the runner gives this step, in milliseconds, or nothing if the request sets no
    /// limit.
    /// </summary>
    private static long? Within(JsonNode step)
    {
        if (step is not JsonObject entries || !entries.TryGetPropertyValue("within", out var within))
        {
            return null;
        }

        return within is JsonValue value && value.TryGetValue<long>(out var milliseconds) && milliseconds >= 0
            ? milliseconds
            : throw InvalidLimit(within?.ToJsonString() ?? "null");
    }

    private static DriverException InvalidLimit(string value) =>
        new($"Expected \"within\" to be a whole number of milliseconds that is 0 or more, got {value}.");

    /// <summary>What is cancelled once that long has passed, or nothing if there is no limit.</summary>
    private static CancellationTokenSource? Limit(long? within)
    {
        if (within is not { } milliseconds)
        {
            return null;
        }

        var limit = new CancellationTokenSource();

        // A timer cannot wait longer than this, which is some 49 days. A longer limit is as good as none.
        if (milliseconds == 0)
        {
            limit.Cancel();
        }
        else if (milliseconds <= uint.MaxValue - 1)
        {
            limit.CancelAfter(TimeSpan.FromMilliseconds(milliseconds));
        }

        return limit;
    }
}

/// <summary>The conversation with the runner went wrong in a way the driver cannot recover from.</summary>
public sealed class DriverException(string message) : Exception(message);
