using System;
using System.IO;
using System.Text;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.Text;

namespace Reglur.Driver.Generator;

/// <summary>
/// For every <c>*.rulebook.json</c> among a project's additional files, writes the types of the
/// rulebook's vocabulary and the <c>Driver</c> class to derive from, into the namespace
/// <c>&lt;RootNamespace&gt;.Rulebook</c>.
/// </summary>
[Generator]
public sealed class RulebookGenerator : IIncrementalGenerator
{
    private static readonly DiagnosticDescriptor Unreadable = new(
        id: "REGLUR001",
        title: "The vocabulary file cannot be used",
        messageFormat: "The vocabulary file '{0}' cannot be used: {1}",
        category: "Reglur",
        defaultSeverity: DiagnosticSeverity.Error,
        isEnabledByDefault: true);

    public void Initialize(IncrementalGeneratorInitializationContext context)
    {
        var files = context.AdditionalTextsProvider
            .Where(static file => file.Path.EndsWith(".rulebook.json", StringComparison.OrdinalIgnoreCase))
            .Select(static (file, cancellation) => (file.Path, Text: file.GetText(cancellation)?.ToString()));
        var rootNamespace = context.AnalyzerConfigOptionsProvider.Select(static (options, _) =>
            options.GlobalOptions.TryGetValue("build_property.RootNamespace", out var name) && name.Length > 0
                ? name
                : null);

        context.RegisterSourceOutput(files.Combine(rootNamespace), static (output, input) =>
        {
            var ((path, text), rootNamespace) = input;
            var @namespace = rootNamespace is null ? "Rulebook" : rootNamespace + ".Rulebook";
            try
            {
                var vocabulary = Vocabulary.Parse(text ?? throw new VocabularyException("it could not be read"));
                var code = new Emitter(vocabulary, @namespace).Emit();
                output.AddSource(Path.GetFileNameWithoutExtension(path) + ".g.cs", SourceText.From(code, Encoding.UTF8));
            }
            catch (VocabularyException problem)
            {
                output.ReportDiagnostic(Diagnostic.Create(Unreadable, Location.None, Path.GetFileName(path), problem.Message));
            }
        });
    }
}
