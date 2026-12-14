using Raun;
using Raun.Model;
using Raun.Reporting;
using Raun.Running;
using Raun.Scheduling;

namespace Admission.Driver;

// The four resources of the rulebook, as Raun knows resources: types, with an attribute for the kind.
[ExclusiveResource]
internal sealed class Database : IContendedResource;

[SharedResource]
internal sealed class Catalog : IContendedResource;

[PooledResource(2)]
internal sealed class Mail : IContendedResource;

[PooledResource(1)]
internal sealed class Desk : IContendedResource;

/// <summary>
/// Carries out the rulebook's actions on a real <see cref="RunLoop"/> and reports what can be seen
/// of it. The loop is given candidates that do nothing but wait to be told how they end, so that
/// "a finishes" and "a faults" are things this driver does.
/// </summary>
/// <remarks>
/// Everything here runs on one thread. The loop continues as far as it can inside the call that
/// let it continue: completing a candidate's task runs the loop's next pass before that call
/// returns. So when an action returns, the loop has settled, and nothing has to wait and see.
/// That rests on the loop awaiting without hopping threads when it does not have to, and this
/// driver fails loudly if it ever sees the loop on another thread.
/// </remarks>
internal sealed class LoopDriver : Rulebook.Driver
{
    private readonly int _thread = Environment.CurrentManagedThreadId;
    private readonly CancellationTokenSource _cancel = new();
    private readonly RunStopSignal _stop = new();
    private readonly Dictionary<string, TaskCompletionSource<IReadOnlyList<StepResult>>> _inFlight = [];
    private readonly List<string> _running = [];
    private readonly HashSet<string> _started = [];

    // The loop says "started" both for a candidate it lets in and for one it reports as never
    // run. Which it is shows a moment later: one that is let in is handed to Hold. So the notice
    // is kept back until then.
    private readonly Dictionary<string, Rulebook.Notice> _saidStarted = [];
    private readonly Dictionary<string, string> _whyNotRun = [];
    private IReadOnlyList<Rulebook.Candidate> _registered = [];
    private RunLoop? _loop;
    private Task? _run;
    private bool _runFinishedSeen;
    private bool _endAnnounced;

    protected override Rulebook.Returned Run(int limit, IReadOnlyList<Rulebook.Candidate> candidates)
    {
        if (_loop is not null || limit == 0 || candidates.Select(candidate => candidate.Name).Distinct().Count() != candidates.Count)
        {
            return Rulebook.Returned.Ignored;
        }

        _registered = candidates;
        List<ScenarioDefinition> definitions = [.. candidates.Select(Definition)];
        _loop = new RunLoop(() => definitions, runScenario: Hold, maxParallelScenarios: limit, stopSignal: _stop);
        _run = _loop.RunAsync(selector: null, new Sink(this), _cancel.Token).AsTask();
        return Settled();
    }

    protected override Rulebook.Returned Finish(string name)
    {
        if (!_inFlight.Remove(name, out var candidate))
        {
            return Rulebook.Returned.Ignored;
        }

        _running.Remove(name);
        candidate.SetResult([]);
        return Settled();
    }

    protected override Rulebook.Returned Fault(string name)
    {
        if (!_inFlight.Remove(name, out var candidate))
        {
            return Rulebook.Returned.Ignored;
        }

        _running.Remove(name);
        candidate.SetException(new InvalidOperationException($"'{name}' was lost outside its steps."));
        return Settled();
    }

    protected override Rulebook.Returned EndsCancelled(string name)
    {
        if (!_inFlight.Remove(name, out var candidate))
        {
            return Rulebook.Returned.Ignored;
        }

        _running.Remove(name);
        candidate.SetCanceled();
        return Settled();
    }

    protected override Rulebook.Returned Cancel()
    {
        _cancel.Cancel();
        return Settled();
    }

    protected override Rulebook.Returned Stop()
    {
        _stop.Request();
        return Settled();
    }

    protected override Rulebook.Loop Loop() => new(
        _loop?.MaxParallelScenarios ?? 0,
        [.. _running.Select(Candidate)],
        [.. _registered.Where(candidate => !_started.Contains(candidate.Name))],
        _started.Count,
        _cancel.IsCancellationRequested,
        _stop.IsStopRequested,
        _run?.IsCompleted ?? false);

    /// <summary>What the loop is given in place of running a scenario: a task this driver completes.</summary>
    private Task<IReadOnlyList<StepResult>> Hold(
        ScenarioDefinition definition, IStepObserver observer, IServiceProvider? services, IReadOnlySet<int>? targets,
        CancellationToken cancellationToken)
    {
        OnTheOneThread();

        // Now it is certain that the loop let this one in.
        if (_saidStarted.Remove(definition.ScenarioId, out var notice))
        {
            Announce(notice);
        }

        _started.Add(definition.ScenarioId);

        // A cancelled run does not end a candidate here: it runs until the rulebook says it finishes.
        var candidate = new TaskCompletionSource<IReadOnlyList<StepResult>>();
        _inFlight.Add(definition.ScenarioId, candidate);
        _running.Add(definition.ScenarioId);
        return candidate.Task;
    }

    /// <summary>
    /// Once the loop has said the run is finished, say so, with who was lost. The rulebook does not
    /// describe the order they are named in, so they are given in the order of the alphabet.
    /// </summary>
    private Rulebook.Returned Settled()
    {
        if (_runFinishedSeen && !_endAnnounced)
        {
            if (_run is not { IsCompleted: true })
            {
                throw new InvalidOperationException("The loop said the run was finished but its task has not ended.");
            }

            _endAnnounced = true;
            var lost = _run.Exception?.Flatten().InnerExceptions
                .Select(problem => problem is ScenarioRunException { ScenarioId: { } id }
                    ? id
                    : throw new InvalidOperationException($"The run ended with something other than a lost scenario: {problem}"))
                .Order(StringComparer.Ordinal)
                .ToList() ?? [];
            Announce(new Rulebook.Notice.RunFinished(lost));
        }

        return Rulebook.Returned.Done;
    }

    private void OnTheOneThread()
    {
        if (Environment.CurrentManagedThreadId != _thread)
        {
            throw new InvalidOperationException(
                "The run loop went on from another thread, so this driver can no longer tell when it has settled.");
        }
    }

    private Rulebook.Candidate Candidate(string name) => _registered.First(candidate => candidate.Name == name);

    private static ScenarioDefinition Definition(Rulebook.Candidate candidate) => new()
    {
        ScenarioId = candidate.Name,
        DisplayName = candidate.Name,
        MethodName = candidate.Name,
        Namespace = "",
        TypeName = "Candidates",
        // One step, so that a candidate the loop reports as never run has a step to carry the reason.
        Nodes =
        [
            new ScenarioNode
            {
                Index = 0,
                StepId = "wait",
                Phase = "When",
                OperationName = "Wait",
                DisplayNameTemplate = "waiting to be told how it ends",
                DependsOn = [],
                Invoke = (_, _) => Task.FromResult<object?>(null),
            },
        ],
        Uses = [.. candidate.Uses.Select(use => new ContendedResourceUse(TokenOf(use.Resource), ModeOf(use.Mode)))],
    };

    private static Type TokenOf(Rulebook.Resource resource) => resource switch
    {
        Rulebook.Resource.Database => typeof(Database),
        Rulebook.Resource.Catalog => typeof(Catalog),
        Rulebook.Resource.Mail => typeof(Mail),
        Rulebook.Resource.Desk => typeof(Desk),
        _ => throw new InvalidOperationException($"Raun has no resource for '{resource}'."),
    };

    private static Rulebook.Why WhyOf(string reason) =>
        reason == ScenarioScheduler.CanceledSkipReason ? Rulebook.Why.Cancelled
        : reason == RunLoop.StoppedSkipReason ? Rulebook.Why.Stopped
        : throw new InvalidOperationException($"The rulebook has no reason for '{reason}'.");

    private static LockMode ModeOf(Rulebook.Mode mode) => mode switch
    {
        Rulebook.Mode.Shared => LockMode.Shared,
        Rulebook.Mode.Exclusive => LockMode.Exclusive,
        _ => throw new InvalidOperationException($"Raun has no mode for '{mode}'."),
    };

    /// <summary>Passes on what the loop reports, as the rulebook's notices.</summary>
    private sealed class Sink(LoopDriver driver) : IRunEventSink
    {
        public ValueTask PublishAsync(RunEvent evt)
        {
            driver.OnTheOneThread();
            switch (evt)
            {
                case ScenarioStarted started:
                    driver._saidStarted[started.Definition.ScenarioId] = new Rulebook.Notice.Started(started.Definition.ScenarioId);
                    break;
                case StepFinished { Result: { Status: StepStatus.Skipped, SkipReason: { } reason } } step:
                    driver._whyNotRun[step.Definition.ScenarioId] = reason;
                    break;
                case ScenarioFinished finished when driver._whyNotRun.Remove(finished.Definition.ScenarioId, out var why):
                    driver._saidStarted.Remove(finished.Definition.ScenarioId);
                    driver.Announce(new Rulebook.Notice.NotRun(finished.Definition.ScenarioId, WhyOf(why)));
                    break;
                case ScenarioFinished finished:
                    driver.Announce(new Rulebook.Notice.Finished(finished.Definition.ScenarioId));
                    break;
                case RunFinished:
                    // Who was lost is only known when the run's task has ended, a moment later.
                    driver._runFinishedSeen = true;
                    break;
            }

            return ValueTask.CompletedTask;
        }
    }
}