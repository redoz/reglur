using System.Collections.Immutable;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.Diagnostics;
using Microsoft.CodeAnalysis.Text;
using Reglur.Driver.Generator;
using Xunit;

namespace Reglur.Driver.Tests;

/// <summary>
/// What the generator writes for a vocabulary file. That its output compiles is checked where it
/// counts: the vending machine's driver is built from it by the real compiler.
/// </summary>
public sealed class GeneratorTests
{
    private const string Small = """
        {
          "reglur": 1,
          "rulebook": "a \"small\" one",
          "fingerprint": "12345",
          "actions": [
            { "name": "move", "inputs": [
              { "name": "class", "type": "int" },
              { "name": "labels", "type": { "list": { "option": "string" } } },
              { "name": "towards", "type": { "option": { "ref": "Side" } } } ] },
            { "name": "rest", "inputs": [] }
          ],
          "returned": { "ref": "Moved" },
          "announced": null,
          "observers": [
            { "name": "theMap", "shownAs": "the map", "slow": false, "view": { "ref": "Map" } },
            { "name": "afterReload", "shownAs": "after a reload", "slow": true, "view": { "ref": "Map" } }
          ],
          "types": {
            "Side":  { "choice": [ { "name": "left", "fields": [] }, { "name": "right", "fields": [] } ] },
            "Moved": { "choice": [
              { "name": "moved", "fields": [ { "name": "by", "type": "nat" } ] },
              { "name": "stuck", "fields": [] } ] },
            "Map":   { "record": [
              { "name": "at", "type": "int" },
              { "name": "seen", "type": { "list": { "list": "bool" } } },
              { "name": "note", "type": { "option": "string" } },
              { "name": "other", "type": { "option": "nat" } } ] }
          }
        }
        """;

    [Fact]
    public void Writes_each_type_in_the_shape_that_suits_it()
    {
        var code = Generated(Small);

        Assert.Contains("namespace Demo.Driver.Rulebook;", code, StringComparison.Ordinal);
        Assert.Contains("internal enum Side", code, StringComparison.Ordinal);
        Assert.Contains("internal closed record Moved", code, StringComparison.Ordinal);
        Assert.Contains("internal sealed record Stuck : Moved;", code, StringComparison.Ordinal);
        Assert.Contains(
            "internal sealed record Map(int At, global::System.Collections.Generic.IReadOnlyList<global::System.Collections.Generic.IReadOnlyList<bool>> Seen, string? Note, int? Other);",
            code,
            StringComparison.Ordinal);
    }

    [Fact]
    public void What_it_writes_compiles_without_a_warning()
    {
        var references = ((string)AppContext.GetData("TRUSTED_PLATFORM_ASSEMBLIES")!)
            .Split(Path.PathSeparator)
            .Append(typeof(Wire).Assembly.Location)
            .Distinct(StringComparer.OrdinalIgnoreCase)
            .Select(path => MetadataReference.CreateFromFile(path));
        var compilation = CSharpCompilation.Create(
            "Generated",
            [CSharpSyntaxTree.ParseText(Generated(Small), new CSharpParseOptions(LanguageVersion.Preview), cancellationToken: TestContext.Current.CancellationToken)],
            references,
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, nullableContextOptions: NullableContextOptions.Enable));

        Assert.Empty(compilation.GetDiagnostics(TestContext.Current.CancellationToken).Where(diagnostic => diagnostic.Severity >= DiagnosticSeverity.Warning));
    }

    [Fact]
    public void A_case_named_like_its_type_is_moved_aside()
    {
        Assert.Contains("internal sealed record MovedCase(int By) : Moved;", Generated(Small), StringComparison.Ordinal);
    }

    [Fact]
    public void Every_action_and_observer_is_a_method_the_driver_must_write()
    {
        var code = Generated(Small);

        Assert.Contains(
            "protected abstract global::Demo.Driver.Rulebook.Moved Move(int @class, global::System.Collections.Generic.IReadOnlyList<string?> labels, global::Demo.Driver.Rulebook.Side? towards);",
            code,
            StringComparison.Ordinal);
        Assert.Contains("protected abstract global::Demo.Driver.Rulebook.Moved Rest();", code, StringComparison.Ordinal);
        Assert.Contains("protected abstract global::Demo.Driver.Rulebook.Map TheMap();", code, StringComparison.Ordinal);
        Assert.Contains("protected abstract global::Demo.Driver.Rulebook.Map AfterReload();", code, StringComparison.Ordinal);
    }

    [Fact]
    public void Slow_observers_are_asked_only_at_thorough_steps()
    {
        var code = Generated(Small);
        var slow = code.IndexOf("\"after a reload\"", code.IndexOf("ISession.Perform", StringComparison.Ordinal), StringComparison.Ordinal);
        var guard = code.LastIndexOf("if (thorough)", slow, StringComparison.Ordinal);
        var quick = code.IndexOf("Sighting(\"the map\"", StringComparison.Ordinal);

        Assert.True(quick >= 0 && guard > quick, "The slow observer must sit behind `if (thorough)`, after the quick one.");
    }

    [Fact]
    public void A_rulebook_that_announces_nothing_gets_no_way_to_announce()
    {
        var code = Generated(Small);

        Assert.DoesNotContain("Announce(", code, StringComparison.Ordinal);
        Assert.Contains("var announced = new global::System.Text.Json.Nodes.JsonArray();", code, StringComparison.Ordinal);
    }

    [Fact]
    public void The_fingerprint_and_the_names_on_the_wire_are_copied_as_they_are()
    {
        var code = Generated(Small);

        Assert.Contains("public const string Fingerprint = \"12345\";", code, StringComparison.Ordinal);
        Assert.Contains("the rulebook \"a \\\"small\\\" one\"", code, StringComparison.Ordinal);
        Assert.Contains("\"move\" => Move(", code, StringComparison.Ordinal);
        Assert.Contains("[\"seen\"] =", code, StringComparison.Ordinal);
    }

    [Fact]
    public void Only_what_travels_each_way_gets_a_reader_or_a_writer()
    {
        var code = Generated(Small);

        Assert.Contains("ReadSide(", code, StringComparison.Ordinal);
        Assert.DoesNotContain("ReadMap(", code, StringComparison.Ordinal);
        Assert.DoesNotContain("Write(global::Demo.Driver.Rulebook.Side value)", code, StringComparison.Ordinal);
        Assert.Contains("Write(global::Demo.Driver.Rulebook.Map value)", code, StringComparison.Ordinal);
    }

    [Fact]
    public void Without_a_root_namespace_the_code_goes_in_Rulebook()
    {
        Assert.Contains("namespace Rulebook;", Generated(Small, rootNamespace: null), StringComparison.Ordinal);
    }

    [Theory]
    [InlineData("{ not json", "not JSON")]
    [InlineData("""{ "reglur": 2 }""", "\"reglur\"")]
    [InlineData("""{ "reglur": 1, "types": {} }""", "\"rulebook\"")]
    [InlineData(
        """{ "reglur": 1, "rulebook": "r", "fingerprint": "f", "actions": [], "returned": { "ref": "Gone" }, "observers": [], "types": {} }""",
        "\"Gone\"")]
    [InlineData(
        """{ "reglur": 1, "rulebook": "r", "fingerprint": "f", "actions": [], "returned": { "map": "nat" }, "observers": [], "types": {} }""",
        "does not know")]
    public void A_file_it_cannot_use_is_an_error_that_says_why(string text, string why)
    {
        var result = Run(text, "Demo.Driver");

        var diagnostic = Assert.Single(result.Diagnostics);
        Assert.Equal("REGLUR001", diagnostic.Id);
        Assert.Equal(DiagnosticSeverity.Error, diagnostic.Severity);
        Assert.Contains("demo.rulebook.json", diagnostic.GetMessage(), StringComparison.Ordinal);
        Assert.Contains(why, diagnostic.GetMessage(), StringComparison.Ordinal);
        Assert.Empty(result.GeneratedTrees);
    }

    [Fact]
    public void Other_additional_files_are_left_alone()
    {
        var result = Run(Small, "Demo.Driver", path: "notes.json");

        Assert.Empty(result.Diagnostics);
        Assert.Empty(result.GeneratedTrees);
    }

    private static string Generated(string vocabulary, string? rootNamespace = "Demo.Driver")
    {
        var result = Run(vocabulary, rootNamespace);
        Assert.Empty(result.Diagnostics);
        return Assert.Single(result.GeneratedTrees).ToString();
    }

    private static GeneratorDriverRunResult Run(string vocabulary, string? rootNamespace, string path = "demo.rulebook.json")
    {
        var driver = CSharpGeneratorDriver.Create(
            generators: [new RulebookGenerator().AsSourceGenerator()],
            additionalTexts: [new InMemoryText(path, vocabulary)],
            optionsProvider: new BuildProperties(rootNamespace));
        return driver.RunGenerators(CSharpCompilation.Create("Demo")).GetRunResult();
    }

    private sealed class InMemoryText(string path, string text) : AdditionalText
    {
        public override string Path => path;

        public override SourceText GetText(CancellationToken cancellationToken = default) => SourceText.From(text);
    }

    private sealed class BuildProperties(string? rootNamespace) : AnalyzerConfigOptionsProvider
    {
        public override AnalyzerConfigOptions GlobalOptions { get; } = new Options(rootNamespace);

        public override AnalyzerConfigOptions GetOptions(SyntaxTree tree) => new Options(null);

        public override AnalyzerConfigOptions GetOptions(AdditionalText textFile) => new Options(null);

        private sealed class Options(string? rootNamespace) : AnalyzerConfigOptions
        {
            public override bool TryGetValue(string key, out string value)
            {
                value = rootNamespace ?? "";
                return key == "build_property.RootNamespace" && rootNamespace is not null;
            }
        }
    }
}
