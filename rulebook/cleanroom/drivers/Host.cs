using System;
using System.Collections.Generic;
using System.Linq;
using System.Text;
using System.Text.Json;
using System.Text.Json.Nodes;
using System.Threading;
using System.Threading.Tasks;

namespace Sample.Rulebook;

internal abstract partial class Driver
{
    public static int Serve(Func<global::Reglur.Driver.Run, Driver> start) => Codec.Serve(start);
    protected CancellationToken Cancellation { get; private set; }

    internal JsonObject Perform(IReadOnlyList<Call> calls, bool grouped, bool thorough, long? ms)
    {
        using var limit = ms.HasValue ? new CancellationTokenSource() : null;
        if (ms == 0) limit!.Cancel();
        else if (ms < uint.MaxValue) limit!.CancelAfter(TimeSpan.FromMilliseconds(ms.Value));
        Cancellation = limit?.Token ?? CancellationToken.None;
        try
        {
            return new JsonObject
            {
                ["returned"] = grouped ? Group(calls) : Invoke(calls[0]),
                ["announced"] = Drain(),
                ["sightings"] = Observe(thorough)
            };
        }
        catch (OperationCanceledException problem) when (Cancellation.IsCancellationRequested)
        {
            throw new TimeoutException($"The driver gave up after {ms} milliseconds.", problem);
        }
        finally { Cancellation = CancellationToken.None; }
    }

    private JsonArray Group(IReadOnlyList<Call> calls)
    {
        if (calls.Count < 2) throw new JsonException("expected a group");
        using var ready = new Barrier(calls.Count);
        var tasks = calls.Select(call => Task.Factory.StartNew(() =>
        {
            ready.SignalAndWait();
            return Invoke(call);
        }, CancellationToken.None, TaskCreationOptions.LongRunning, TaskScheduler.Default)).ToArray();
        try { Task.WaitAll(tasks); }
        catch (AggregateException) { throw tasks.First(t => t.IsFaulted).Exception!.InnerException!; }
        return new JsonArray(tasks.Select(t => t.Result).ToArray());
    }
}

internal static partial class Codec
{
    private static JsonNode? Answer(JsonElement message, ref Driver? session,
        Func<global::Reglur.Driver.Run, Driver> start, global::Reglur.Driver.ProbeLog probes)
    {
        var (tag, body) = Choice(message);
        if (tag == "stop" && body.ValueKind == JsonValueKind.Undefined) return null;
        if (tag == "hello" && body.ValueKind == JsonValueKind.Object)
        {
            return new JsonObject { ["hello"] = new JsonObject { ["protocol"] = 2, ["fingerprint"] = Driver.Fingerprint } };
        }
        if (tag == "start")
        {
            var run = new global::Reglur.Driver.Run(Text(body.GetProperty("run")), Text(body.GetProperty("scenario")));
            (session as IDisposable)?.Dispose();
            session = null;
            session = start(run);
            return JsonValue.Create("started");
        }
        var world = session ?? throw new JsonException("no start");
        var thorough = body.GetProperty("thorough").GetBoolean();
        long? ms = body.TryGetProperty("within", out var budget) ? budget.GetInt64() : null;
        if (ms < 0) throw new JsonException("negative limit");
        IReadOnlyList<Call> calls = tag switch
        {
            "perform" => [ReadCall(body.GetProperty("action"))],
            "together" => ReadList(body.GetProperty("actions"), ReadCall),
            _ => throw new JsonException("unknown command")
        };
        var report = world.Perform(calls, tag == "together", thorough, ms);
        if (probes.Collect() is { } reached) report["reached"] = reached;
        return new JsonObject { [tag == "perform" ? "performed" : "performedTogether"] = report };
    }

    internal static int Serve(Func<global::Reglur.Driver.Run, Driver> start)
    {
        Console.InputEncoding = Console.OutputEncoding = new UTF8Encoding(false, true);
        Driver? session = null;
        var probes = new global::Reglur.Driver.ProbeLog();
        try
        {
            while (Console.ReadLine() is { } line)
            {
                var answer = Answer(Parse(line), ref session, start, probes);
                if (answer is null) break;
                Console.WriteLine(answer.ToJsonString());
                Console.Out.Flush();
            }
            return 0;
        }
        catch (Exception problem)
        {
            Console.Error.WriteLine(problem.Message);
            return 1;
        }
        finally { (session as IDisposable)?.Dispose(); }
    }
}
