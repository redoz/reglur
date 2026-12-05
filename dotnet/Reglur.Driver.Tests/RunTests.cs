using Xunit;

namespace Reglur.Driver.Tests;

public sealed class RunTests
{
    private static readonly Run Fourteenth = new("k7f3q2-014", "someone else gets there first");

    [Fact]
    public void Keeps_its_id_and_its_scenario()
    {
        Assert.Equal("k7f3q2-014", Fourteenth.Id);
        Assert.Equal("someone else gets there first", Fourteenth.Scenario);
    }

    [Fact]
    public void A_name_is_the_plain_name_with_the_id_after_it()
    {
        Assert.Equal("Jane-k7f3q2-014", Fourteenth.Name("Jane"));
    }

    [Fact]
    public void Two_runs_never_make_the_same_name()
    {
        var fifteenth = new Run("k7f3q2-015", Fourteenth.Scenario);

        Assert.NotEqual(Fourteenth.Name("Jane"), fifteenth.Name("Jane"));
    }

    [Theory]
    [InlineData("Jane")]
    [InlineData("")]
    [InlineData("Mary-Jane")]
    public void The_plain_name_comes_back_out_of_a_name(string plain)
    {
        Assert.Equal(plain, Fourteenth.Plain(Fourteenth.Name(plain)));
    }

    [Theory]
    [InlineData("Jane")]
    [InlineData("Jane-k7f3q2-015")]
    [InlineData("k7f3q2-014")]
    [InlineData("Jane-k7f3q2-014-again")]
    [InlineData("")]
    public void A_text_without_the_ending_is_left_as_it_is(string text)
    {
        Assert.Equal(text, Fourteenth.Plain(text));
    }

    [Fact]
    public void Only_the_ending_is_taken_off()
    {
        Assert.Equal("-k7f3q2-014", Fourteenth.Plain("-k7f3q2-014-k7f3q2-014"));
    }
}
