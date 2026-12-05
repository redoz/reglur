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
    JsonObject Perform(JsonNode action, bool thorough);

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
    JsonObject PerformTogether(IReadOnlyList<JsonNode> actions, bool thorough);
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
        var utf8 = new UTF8Encoding(encoderShouldEmitUTF8Identifier: false);
        using var requests = new StreamReader(Console.OpenStandardInput(), utf8);
        using var answers = new StreamWriter(Console.OpenStandardOutput(), utf8);
        return Serve(fingerprint, start, requests, answers, Console.Error);
    }

    /// <summary>The same, over any reader and writers. For tests.</summary>
    public static int Serve(
        string? fingerprint, Func<Run, ISession> start, TextReader requests, TextWriter answers, TextWriter errors)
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
                try
                {
                    var request = JsonNode.Parse(line) ?? throw new DriverException("The request is null.");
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
                        answer = new JsonObject
                        {
                            ["performed"] = running.Perform(action, Wire.Flag(perform["thorough"])),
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
                        answer = new JsonObject
                        {
                            ["performedTogether"] = running.PerformTogether(actions, Wire.Flag(together["thorough"])),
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
                    errors.WriteLine($"The driver failed while answering{where}: {line}");
                    errors.WriteLine(problem is DriverException or JsonException ? problem.Message : problem.ToString());
                    return 1;
                }

                answers.WriteLine(answer.ToJsonString());
                answers.Flush();
            }

            return 0;
        }
        finally
        {
            (session as IDisposable)?.Dispose();
        }
    }
}

/// <summary>The conversation with the runner went wrong in a way the driver cannot recover from.</summary>
public sealed class DriverException(string message) : Exception(message);
