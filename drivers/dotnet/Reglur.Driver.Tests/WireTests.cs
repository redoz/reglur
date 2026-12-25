using System.Text.Json.Nodes;
using Xunit;

namespace Reglur.Driver.Tests;

public sealed class WireTests
{
    private static JsonNode? Json(string text) => JsonNode.Parse(text);

    [Fact]
    public void A_wide_driver_checks_requests_replies_and_optional_observations()
    {
        const string vocabulary = """
            {"reglur":1,"rulebook":"Counter","fingerprint":"f","types":{},
             "actions":[{"name":"set","inputs":[{"name":"number","type":"int"}]}],
             "returned":"nat","announced":"int","observers":[
               {"name":"total","shownAs":"total","view":"nat","slow":false},
               {"name":"previous","shownAs":"previous","view":{"option":"int"},"slow":false},
               {"name":"values","shownAs":"values","view":{"list":"int"},"slow":true}]}
            """;
        const string driver = """
            namespace Demo.Driver;
            public static class Entry
            {
                public static global::Reglur.Driver.ISession Start(global::Reglur.Driver.Run run) => new Counter();
            }
            internal sealed class Counter : Rulebook.Driver
            {
                private long _total;
                protected override long Set(long number) { Announce(number); return _total = number; }
                protected override long Total() => _total;
                protected override long? Previous() => null;
                protected override System.Collections.Generic.IReadOnlyList<long> Values() => [_total];
            }
            """;
        var start = TogetherTests.Build(vocabulary, driver, "64");
        var counter = start(new Run("counter", "one"));
        var cancellation = TestContext.Current.CancellationToken;
        var reply = counter.Perform(Json("""{"set":{"number":9223372036854775807}}""")!, true, cancellation);
        Assert.Equal(long.MaxValue, Wire.Nat64(reply["returned"]));
        Assert.Equal(long.MaxValue, Wire.Int64(reply["announced"]![0]));
        var views = reply["sightings"]!;
        Assert.Equal(long.MaxValue, Wire.Nat64(views[0]!["view"]));
        Assert.Null(Wire.Field(views[1], "view"));
        Assert.Equal(long.MaxValue, Wire.Int64(views[2]!["view"]![0]));
        Assert.Throws<DriverException>(() => counter.Perform(Json("""{"set":{"number":-1}}""")!, true, cancellation));
        Assert.Equal(long.MinValue, Wire.Int64(Json("-9223372036854775808")));
        foreach (var invalid in new[] { "9223372036854775808", "-9223372036854775809", "1.5", "1e2", "true" })
            Assert.Throws<DriverException>(() => Wire.Int64(Json(invalid)));
        Assert.Throws<DriverException>(() => Wire.Nat64(Json("-1")));
    }

    [Fact]
    public void Reads_the_simple_values()
    {
        Assert.Equal(7, Wire.Nat(Json("7")));
        Assert.Equal(-7, Wire.Int(Json("-7")));
        Assert.Equal("seven", Wire.Text(Json("\"seven\"")));
        Assert.True(Wire.Flag(Json("true")));
        Assert.Equal([1, 2, 3], Wire.List(Json("[1,2,3]"), Wire.Nat));
    }

    [Theory]
    [InlineData("-1")]
    [InlineData("1.5")]
    [InlineData("99999999999")]
    [InlineData("\"1\"")]
    [InlineData("null")]
    public void A_number_must_be_whole_fit_and_not_be_negative(string text)
    {
        Assert.Throws<DriverException>(() => Wire.Nat(Json(text)));
    }

    [Fact]
    public void Says_what_it_got_when_it_is_the_wrong_kind_of_thing()
    {
        Assert.Contains("[1]", Assert.Throws<DriverException>(() => Wire.Text(Json("[1]"))).Message, StringComparison.Ordinal);
        Assert.Contains("null", Assert.Throws<DriverException>(() => Wire.Flag(null)).Message, StringComparison.Ordinal);
        Assert.Throws<DriverException>(() => Wire.List(Json("{}"), Wire.Nat));
    }

    [Fact]
    public void A_field_must_be_there_but_may_be_null()
    {
        Assert.Null(Wire.Field(Json("""{"label":null}"""), "label"));
        Assert.Contains("'label'", Assert.Throws<DriverException>(() => Wire.Field(Json("{}"), "label")).Message, StringComparison.Ordinal);
    }

    [Fact]
    public void A_case_is_its_name_or_an_object_with_one_key()
    {
        Assert.Equal(("cancel", null), Wire.Case(Json("\"cancel\"")));

        var (name, fields) = Wire.Case(Json("""{"select":{"slot":2}}"""));
        Assert.Equal("select", name);
        Assert.Equal(2, Wire.Nat(Wire.Field(fields, "slot")));

        Assert.Throws<DriverException>(() => Wire.Case(Json("""{"a":1,"b":2}""")));
        Assert.Throws<DriverException>(() => Wire.Case(Json("[]")));
    }

    [Fact]
    public void Writes_what_it_reads()
    {
        Assert.Equal("7", Wire.Node(7).ToJsonString());
        Assert.Equal("true", Wire.Node(true).ToJsonString());
        Assert.Equal("\"seven\"", Wire.Node("seven").ToJsonString());
        Assert.Equal("[1,2]", Wire.Node([1, 2], Wire.Node).ToJsonString());
        Assert.Equal(
            """{"observer":"the display","view":{"credit":5}}""",
            Wire.Sighting("the display", new JsonObject { ["credit"] = 5 }).ToJsonString());
    }
}
