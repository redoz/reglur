using System.Reflection;

// Loaded into the driver process (DOTNET_STARTUP_HOOKS) only when ADMISSION_MUTATION_TRACE is set.
// The runtime requires this exact shape: a type StartupHook, in no namespace, with Initialize().
// It touches nothing but the base library, so that loading this assembly into the driver pulls in
// none of the test framework.
#pragma warning disable CA1050 // Declare types in namespaces
internal static class StartupHook
#pragma warning restore CA1050
{
    public static void Initialize()
    {
        var file = Environment.GetEnvironmentVariable("ADMISSION_MUTATION_TRACE");
        if (string.IsNullOrEmpty(file))
        {
            return;
        }

        // When the driver is about to end, say which Raun.dll it had loaded and which mutant was
        // on in it. By then the loop has run, so ActiveMutant is what the mutated code itself read.
        AppDomain.CurrentDomain.ProcessExit += (_, _) =>
        {
            var raun = AppDomain.CurrentDomain.GetAssemblies().FirstOrDefault(assembly => assembly.GetName().Name == "Raun");
            var control = raun?.GetTypes().FirstOrDefault(type => type.Name == "MutantControl");
            var active = control?.GetField("ActiveMutant", BindingFlags.Public | BindingFlags.Static)?.GetValue(null);
            Admission.Mutation.Trace.Add(
                file,
                $"driver\tpid={Environment.ProcessId}\tmutant={active ?? "none"}\traun={raun?.Location ?? "not loaded"}\tsaid={Environment.GetEnvironmentVariable("ADMISSION_ACTIVE_MUTANT")}");
        };
    }
}
