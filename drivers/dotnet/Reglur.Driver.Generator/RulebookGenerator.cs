using System;
using System.IO;
using System.Text;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.Text;

namespace Reglur.Driver.Generator;

/// <summary>
/// For the <c>*.rulebook.json</c> among a project's additional files, writes the types of the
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
        var settings = context.AnalyzerConfigOptionsProvider.Select(static (options, _) =>
        {
            options.GlobalOptions.TryGetValue("build_property.RootNamespace", out var name);
            options.GlobalOptions.TryGetValue("build_property.ReglurIntegerBits", out var bits);
            return (RootNamespace: string.IsNullOrEmpty(name) ? null : name, Bits: bits);
        });

        context.RegisterSourceOutput(files.Collect().Combine(settings), static (output, input) =>
        {
            var (books, (rootNamespace, bits)) = input;
            if (books.IsEmpty) return;
            var (path, text) = books[0];
            try
            {
                if (books.Length > 1)
                    throw new VocabularyException("include only one .rulebook.json file per project");
                var @namespace = DriverNamespace(rootNamespace);
                var vocabulary = Vocabulary.Parse(text ?? throw new VocabularyException("it could not be read"));
                if (bits is not (null or "" or "32" or "64"))
                    throw new VocabularyException("ReglurIntegerBits must be 32 or 64");
                var code = new Emitter(vocabulary, @namespace, bits == "64").Emit();
                output.AddSource(Path.GetFileNameWithoutExtension(path) + ".g.cs", SourceText.From(code, Encoding.UTF8));
            }
            catch (VocabularyException problem)
            {
                output.ReportDiagnostic(Diagnostic.Create(Unreadable, Location.None, Path.GetFileName(path), problem.Message));
            }
        });
    }

    private static string DriverNamespace(string? root)
    {
        if (root is null) return "Rulebook";
        foreach (var part in root.Split('.'))
        {
            var escaped = part.StartsWith("@", StringComparison.Ordinal);
            if (!Identifiers.Valid(escaped ? part.Substring(1) : part) ||
                (!escaped && SyntaxFacts.GetKeywordKind(part) != SyntaxKind.None))
                throw new VocabularyException($"invalid RootNamespace '{root}'");
        }
        return root + ".Rulebook";
    }
}
