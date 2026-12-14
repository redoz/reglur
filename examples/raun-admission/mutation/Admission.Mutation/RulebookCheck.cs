using System.Diagnostics;
using System.Reflection;
using System.Text;
using Microsoft.VisualStudio.TestTools.UnitTesting;

namespace Admission.Mutation;

/// <summary>
/// The only test: start the rulebook check (admission.exe) against the driver in this test's own
/// output folder, and require that it finds nothing wrong.
/// </summary>
/// <remarks>
/// Under Stryker.NET the Raun.dll in that folder carries every mutant, and one is switched on at run
/// time. Stryker switches it on in the test host. The code that is checked runs in another process,
/// the driver, so this test reads which mutant is on here and tells the driver.
/// </remarks>
[TestClass]
public sealed class RulebookCheck
{
    /// <summary>Path of admission.exe. Required.</summary>
    private const string CheckerVariable = "ADMISSION_CHECKER";

    /// <summary>"run" (the default) or "laws".</summary>
    private const string CheckVariable = "ADMISSION_CHECK";

    /// <summary>Optional. A file to which every check, and every driver process, adds a line.</summary>
    private const string TraceVariable = "ADMISSION_MUTATION_TRACE";

    /// <summary>The variable the driver's copy of Stryker's MutantControl is told to read.</summary>
    private const string MutantVariable = "ADMISSION_ACTIVE_MUTANT";

    /// <summary>
    /// Longer than any honest check (about a second), shorter than Stryker's own time limit, so that
    /// a loop that never ends fails here, where the processes it started can be stopped.
    /// </summary>
    private static readonly TimeSpan Limit = TimeSpan.FromSeconds(60);

    [TestMethod]
    public void RunLoopBehavesAsTheRulebookSays()
    {
        var checker = Environment.GetEnvironmentVariable(CheckerVariable);
        Assert.IsFalse(string.IsNullOrEmpty(checker), $"Set {CheckerVariable} to the path of admission.exe.");
        Assert.IsTrue(File.Exists(checker), $"There is no checker at '{checker}'.");

        var here = AppContext.BaseDirectory;
        var driver = Path.Combine(here, "Admission.Driver.exe");
        Assert.IsTrue(File.Exists(driver), $"There is no driver at '{driver}'.");

        var check = Environment.GetEnvironmentVariable(CheckVariable) is { Length: > 0 } named ? named : "run";
        var start = new ProcessStartInfo(checker!)
        {
            RedirectStandardOutput = true,
            RedirectStandardError = true,
            UseShellExecute = false,
            CreateNoWindow = true,
            WorkingDirectory = here,
        };
        start.ArgumentList.Add(check);
        if (check == "run")
        {
            // A step that is not answered in 5 seconds is a loop that hangs.
            foreach (var argument in (string[])["--jobs", "4", "--step-seconds", "5", "--run-seconds", "45"])
            {
                start.ArgumentList.Add(argument);
            }
        }

        start.ArgumentList.Add(driver);

        // The driver is a child of the checker, and inherits this.
        var mutant = ActiveMutant();
        foreach (var name in start.Environment.Keys.Where(name => name.StartsWith("STRYKER_", StringComparison.OrdinalIgnoreCase)).ToList())
        {
            start.Environment.Remove(name);
        }

        start.Environment["STRYKER_MUTANT_ID_CONTROL_VAR"] = MutantVariable;
        start.Environment[MutantVariable] = mutant.ToString(System.Globalization.CultureInfo.InvariantCulture);

        var trace = Environment.GetEnvironmentVariable(TraceVariable);
        if (!string.IsNullOrEmpty(trace))
        {
            // The driver says for itself which Raun.dll it loaded and which mutant is on in it.
            start.Environment["DOTNET_STARTUP_HOOKS"] = typeof(RulebookCheck).Assembly.Location;
        }

        var output = new StringBuilder();
        string? last = null;
        void Keep(string? line)
        {
            if (line is null)
            {
                return;
            }

            lock (output)
            {
                output.AppendLine(line);
                if (line.Trim().Length > 0)
                {
                    last = line;
                }
            }
        }

        using var process = new Process { StartInfo = start };
        process.OutputDataReceived += (_, e) => Keep(e.Data);
        process.ErrorDataReceived += (_, e) => Keep(e.Data);
        process.Start();
        process.BeginOutputReadLine();
        process.BeginErrorReadLine();

        var ended = process.WaitForExit(Limit);
        if (!ended)
        {
            process.Kill(entireProcessTree: true);
        }

        process.WaitForExit();
        var verdict = ended ? $"exit {process.ExitCode}" : "no end";
        if (!string.IsNullOrEmpty(trace))
        {
            Trace.Add(trace, $"check\tmutant={mutant}\t{check}\t{verdict}\t{last}");
        }

        if (!ended)
        {
            Assert.Fail($"mutant {mutant}: the check did not end within {Limit.TotalSeconds:0} seconds and was stopped.\n{Tail(output)}");
        }

        Assert.AreEqual(0, process.ExitCode, $"mutant {mutant}: the check found something wrong: {last}\n{Tail(output)}");
    }

    /// <summary>
    /// The mutant Stryker has switched on in this process, or -1 when there is none (or when Raun.dll
    /// is not a mutated one at all).
    /// </summary>
    private static int ActiveMutant()
    {
        // Stryker compiles a class Stryker.MutantControl into the mutated assembly. Every mutant is
        // guarded by MutantControl.IsActive(id), which compares with the field ActiveMutant.
        var control = typeof(Raun.Running.RunLoop).Assembly.GetTypes().FirstOrDefault(type => type.Name == "MutantControl");
        if (control is null)
        {
            return -1;
        }

        const BindingFlags Static = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Static;
        var capturing = control.GetField("CaptureCoverage", Static)?.GetValue(null) is true;
        if (!capturing)
        {
            // Asking about a mutant that does not exist makes the class find out which one is on,
            // by whatever means the runner in use gave it, exactly as mutated code would.
            control.GetMethod("IsActive", Static)?.Invoke(null, [int.MinValue]);
        }

        var active = control.GetField("ActiveMutant", Static)?.GetValue(null) as int? ?? -1;
        return active < 0 ? -1 : active;
    }

    private static string Tail(StringBuilder output)
    {
        lock (output)
        {
            var lines = output.ToString().Split('\n', StringSplitOptions.RemoveEmptyEntries | StringSplitOptions.TrimEntries);
            return string.Join('\n', lines.TakeLast(25));
        }
    }
}

internal static class Trace
{
    public static void Add(string file, string line)
    {
        // Several driver processes write at once.
        for (var attempt = 0; attempt < 50; attempt++)
        {
            try
            {
                using var stream = new FileStream(file, FileMode.Append, FileAccess.Write, FileShare.Read);
                using var writer = new StreamWriter(stream);
                writer.WriteLine(line);
                return;
            }
            catch (IOException)
            {
                Thread.Sleep(5);
            }
        }
    }
}
