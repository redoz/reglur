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
            { "name": "rest", "fixture": true, "inputs": [] }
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

    /// <summary>A vocabulary with a handle in every place a type can be.</summary>
    private const string Booked = """
        {
          "reglur": 1,
          "rulebook": "bookings",
          "fingerprint": "777",
          "actions": [
            { "name": "book", "inputs": [] },
            { "name": "cancel", "inputs": [ { "name": "booking", "type": { "handle": "booking" } } ] },
            { "name": "cancelAll", "inputs": [ { "name": "bookings", "type": { "list": { "handle": "booking" } } } ] },
            { "name": "swap", "inputs": [ { "name": "pair", "type": { "ref": "Pair" } } ] },
            { "name": "repeat", "inputs": [ { "name": "last", "type": { "ref": "Outcome" } } ] }
          ],
          "returned": { "ref": "Outcome" },
          "announced": { "handle": "booking" },
          "observers": [
            { "name": "desk", "shownAs": "the front desk", "slow": false, "view": { "ref": "Desk" } }
          ],
          "types": {
            "Outcome": { "choice": [
              { "name": "booked", "fields": [ { "name": "number", "type": { "handle": "booking" } } ] },
              { "name": "gone", "fields": [] } ] },
            "Pair":    { "record": [
              { "name": "from", "type": { "handle": "booking" } },
              { "name": "to", "type": { "option": { "handle": "booking" } } } ] },
            "Desk":    { "record": [
              { "name": "latest", "type": { "handle": "booking" } },
              { "name": "open", "type": { "list": { "handle": "booking" } } },
              { "name": "held", "type": { "option": { "handle": "booking" } } } ] }
          }
        }
        """;

    [Fact]
    public void A_handle_as_an_action_input_is_a_string_read_as_text()
    {
        var code = Generated(Booked);

        Assert.Contains("protected abstract global::Demo.Driver.Rulebook.Outcome Cancel(string booking);", code, StringComparison.Ordinal);
        Assert.Contains(
            "global::Reglur.Driver.Wire.Text(global::Reglur.Driver.Wire.Field(inputs, \"booking\"))",
            code,
            StringComparison.Ordinal);
    }

    [Fact]
    public void A_handle_as_a_record_field_is_a_string_written_as_text()
    {
        var code = Generated(Booked);

        Assert.Contains(
            "internal sealed record Desk(string Latest, global::System.Collections.Generic.IReadOnlyList<string> Open, string? Held);",
            code,
            StringComparison.Ordinal);
        Assert.Contains("[\"latest\"] = global::Reglur.Driver.Wire.Node(value.Latest)", code, StringComparison.Ordinal);
        Assert.Contains("internal sealed record Pair(string From, string? To);", code, StringComparison.Ordinal);
        Assert.Contains(
            "new(global::Reglur.Driver.Wire.Text(global::Reglur.Driver.Wire.Field(node, \"from\")), ",
            code,
            StringComparison.Ordinal);
    }

    [Fact]
    public void A_handle_inside_a_list_is_a_string_there_too()
    {
        var code = Generated(Booked);

        Assert.Contains(
            "CancelAll(global::System.Collections.Generic.IReadOnlyList<string> bookings);",
            code,
            StringComparison.Ordinal);
        Assert.Contains(
            "global::Reglur.Driver.Wire.List(global::Reglur.Driver.Wire.Field(inputs, \"bookings\"), item0 => global::Reglur.Driver.Wire.Text(item0))",
            code,
            StringComparison.Ordinal);
        Assert.Contains(
            "[\"open\"] = global::Reglur.Driver.Wire.Node(value.Open, item0 => global::Reglur.Driver.Wire.Node(item0))",
            code,
            StringComparison.Ordinal);
    }

    [Fact]
    public void A_handle_in_a_case_of_a_choice_is_a_string_both_ways()
    {
        var code = Generated(Booked);

        Assert.Contains("internal sealed record Booked(string Number) : Outcome;", code, StringComparison.Ordinal);
        Assert.Contains("[\"number\"] = global::Reglur.Driver.Wire.Node(it.Number)", code, StringComparison.Ordinal);
        Assert.Contains(
            "\"booked\" => new global::Demo.Driver.Rulebook.Outcome.Booked(global::Reglur.Driver.Wire.Text(global::Reglur.Driver.Wire.Field(fields, \"number\"))),",
            code,
            StringComparison.Ordinal);
    }

    [Fact]
    public void A_handle_that_is_announced_is_a_string()
    {
        Assert.Contains("protected void Announce(string announced)", Generated(Booked), StringComparison.Ordinal);
    }

    [Fact]
    public void Only_a_driver_with_handles_is_told_about_the_ones_never_given_out()
    {
        Assert.Contains("<c>?booking-7</c>", Generated(Booked), StringComparison.Ordinal);
        Assert.DoesNotContain("handle", Generated(Small), StringComparison.Ordinal);
    }

    [Fact]
    public void Serve_is_given_the_run()
    {
        Assert.Contains(
            "public static int Serve(global::System.Func<global::Reglur.Driver.Run, Driver> start) =>",
            Generated(Small),
            StringComparison.Ordinal);
    }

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
    public void Recursive_records_need_a_finite_value_and_unambiguous_nulls()
    {
        const string field = """{ "name": "note", "type": { "option": "string" } }""";
        string MapWith(string type) =>
            Small.Replace(field, $$"""{ "name": "next", "type": {{type}} }""", StringComparison.Ordinal);

        AssertCompiles(MapWith("""{ "option": { "ref": "Map" } }"""));
        AssertRejected(MapWith("""{ "ref": "Map" }"""), "no finite value for Map");
        AssertRejected(MapWith("""{ "option": { "option": "int" } }"""), "adjacent options");
    }

    [Theory]
    [InlineData(Small)]
    [InlineData(Booked)]
    public void What_it_writes_compiles_without_a_warning(string vocabulary) => AssertCompiles(vocabulary);

    private static void AssertCompiles(string vocabulary)
    {
        var references = ((string)AppContext.GetData("TRUSTED_PLATFORM_ASSEMBLIES")!)
            .Split(Path.PathSeparator)
            .Append(typeof(Wire).Assembly.Location)
            .Distinct(StringComparer.OrdinalIgnoreCase)
            .Select(path => MetadataReference.CreateFromFile(path));
        var compilation = CSharpCompilation.Create(
            "Generated",
            [CSharpSyntaxTree.ParseText(Generated(vocabulary), new CSharpParseOptions(LanguageVersion.Preview), cancellationToken: TestContext.Current.CancellationToken)],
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
    public void Announcing_is_guarded_so_that_several_threads_can_do_it_at_once()
    {
        var code = Generated(Booked);
        var announce = code.IndexOf("protected void Announce(string announced)", StringComparison.Ordinal);
        var guard = code.IndexOf("lock (_announcing)", announce, StringComparison.Ordinal);
        var add = code.IndexOf("_announced.Add(announced);", announce, StringComparison.Ordinal);

        Assert.True(announce >= 0 && guard > announce && add > guard, "Announce must add to the list inside the lock.");
    }

    [Theory]
    [InlineData(Small)]
    [InlineData(Booked)]
    public void The_driver_is_told_that_its_actions_may_be_called_from_several_threads(string vocabulary)
    {
        var code = Generated(vocabulary);

        Assert.Contains("called from several threads at the", code, StringComparison.Ordinal);
        Assert.Contains("must guard it", code, StringComparison.Ordinal);
        Assert.Contains("should not be given such scenarios", code, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData(Small)]
    [InlineData(Booked)]
    public void The_driver_is_given_the_limit_of_the_step_to_pass_on_and_is_told_what_it_is_for(string vocabulary)
    {
        var code = Generated(vocabulary);

        Assert.Contains(
            "protected global::System.Threading.CancellationToken Cancellation { get; private set; }",
            code,
            StringComparison.Ordinal);
        Assert.Contains("The runner gives each step a limit", code, StringComparison.Ordinal);
        Assert.Contains("<c>http.Send(request, Cancellation)</c>", code, StringComparison.Ordinal);
        Assert.Equal(2, System.Text.RegularExpressions.Regex.Matches(code, "stopped from outside a moment later").Count);
        Assert.Equal(2, System.Text.RegularExpressions.Regex.Matches(code, "reported as cut short either").Count);
    }

    [Fact]
    public void The_limit_is_set_for_the_length_of_a_step_and_taken_away_after_it()
    {
        var code = Generated(Small);

        Assert.Equal(2, System.Text.RegularExpressions.Regex.Matches(code, "Cancellation = cancellation;").Count);
        Assert.Equal(
            2,
            System.Text.RegularExpressions.Regex.Matches(
                code, @"finally\s*\{\s*Cancellation = global::System\.Threading\.CancellationToken\.None;\s*\}").Count);
    }

    [Fact]
    public void Actions_taken_together_go_through_the_same_methods_as_one_alone()
    {
        var code = Generated(Small);
        var together = code.IndexOf("ISession.PerformTogether(", StringComparison.Ordinal);

        Assert.True(together >= 0, "The driver must carry out actions together.");
        Assert.Contains("BindAction(actions[index])", code[together..], StringComparison.Ordinal);
        Assert.Contains("BindAction(action)", code[..together], StringComparison.Ordinal);
        Assert.Single(System.Text.RegularExpressions.Regex.Matches(code, "=> Move\\("));
    }

    [Fact]
    public void The_fingerprint_and_the_names_on_the_wire_are_copied_as_they_are()
    {
        var code = Generated(Small);

        Assert.Contains("public const string Fingerprint = \"12345\";", code, StringComparison.Ordinal);
        Assert.Contains("the rulebook \"a \\\"small\\\" one\"", code, StringComparison.Ordinal);
        Assert.Contains("case \"move\":", code, StringComparison.Ordinal);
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
    [InlineData("""{"name":1,"n\u0061me":2}""", "not JSON")]
    [InlineData("""{"\uD800":true}""", "not JSON")]
    [InlineData("""["\uDC00"]""", "not JSON")]
    [InlineData("01", "not JSON")]
    [InlineData("1.0", "signed 64-bit integer")]
    [InlineData("1e0", "signed 64-bit integer")]
    [InlineData("9223372036854775808", "signed 64-bit integer")]
    [InlineData("-9223372036854775809", "signed 64-bit integer")]
    public void Invalid_values_in_ignored_fields_take_precedence_over_the_version(string value, string why) =>
        AssertRejected($$"""{"reglur":2,"ignored":{{value}}}""", why);

    [Fact]
    public void The_depth_limit_includes_the_vocabulary_object()
    {
        static string Nested(int arrays) =>
            "{\"ignored\":" + new string('[', arrays) + "0" + new string(']', arrays) + "," + Small[1..];

        Assert.Equal(Generated(Small), Generated(Nested(127)));
        AssertRejected(Nested(128), "not JSON");
    }

    [Fact]
    public void Valid_extra_fields_leave_the_generated_code_unchanged()
    {
        const string extra = """{"ignored":[-9223372036854775808,9223372036854775807,"\uD83D\uDE80"],""";
        Assert.Equal(Generated(Small), Generated(extra + Small[1..]));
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
    [InlineData(
        """{ "reglur": 1, "rulebook": "r", "fingerprint": "f", "actions": [], "returned": { "handle": 7 }, "observers": [], "types": {} }""",
        "the kind of a handle is not text")]
    public void A_file_it_cannot_use_is_an_error_that_says_why(string text, string why) =>
        AssertRejected(text, why);

    private static void AssertRejected(string text, string why)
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

    [Fact]
    public void Unsupported_integer_widths_are_rejected()
    {
        var result = Run(Small, null, bits: "16");
        Assert.Empty(result.GeneratedTrees);
        Assert.Contains("ReglurIntegerBits", Assert.Single(result.Diagnostics).GetMessage(), StringComparison.Ordinal);
    }

    internal static string Generated(string vocabulary, string? rootNamespace = "Demo.Driver", string? bits = null)
    {
        var result = Run(vocabulary, rootNamespace, bits: bits);
        Assert.Empty(result.Diagnostics);
        return Assert.Single(result.GeneratedTrees).ToString();
    }

    private static GeneratorDriverRunResult Run(string vocabulary, string? rootNamespace, string path = "demo.rulebook.json", string? bits = null)
    {
        var driver = CSharpGeneratorDriver.Create(
            generators: [new RulebookGenerator().AsSourceGenerator()],
            additionalTexts: [new InMemoryText(path, vocabulary)],
            optionsProvider: new BuildProperties(rootNamespace, bits));
        return driver.RunGenerators(CSharpCompilation.Create("Demo")).GetRunResult();
    }

    private sealed class InMemoryText(string path, string text) : AdditionalText
    {
        public override string Path => path;

        public override SourceText GetText(CancellationToken cancellationToken = default) => SourceText.From(text);
    }

    private sealed class BuildProperties(string? rootNamespace, string? bits) : AnalyzerConfigOptionsProvider
    {
        public override AnalyzerConfigOptions GlobalOptions { get; } = new Options(rootNamespace, bits);

        public override AnalyzerConfigOptions GetOptions(SyntaxTree tree) => new Options(null);

        public override AnalyzerConfigOptions GetOptions(AdditionalText textFile) => new Options(null);

        private sealed class Options(string? rootNamespace, string? bits = null) : AnalyzerConfigOptions
        {
            public override bool TryGetValue(string key, out string value)
            {
                value = key switch
                {
                    "build_property.RootNamespace" => rootNamespace ?? "",
                    "build_property.ReglurIntegerBits" => bits ?? "",
                    _ => "",
                };
                return value.Length > 0;
            }
        }
    }
}
