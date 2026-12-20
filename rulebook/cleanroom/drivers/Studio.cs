namespace Sample.Rulebook;

internal static class Studio
{
    internal static Swatch Copy(Swatch item) =>
        new(item.Type, item.Class, System.Linq.Enumerable.ToArray(
            System.Linq.Enumerable.Select(item.Layers, CopyInk)), item.Offset);

    private static Ink CopyInk(Ink ink) => ink switch
    {
        Ink.Clear => new Ink.Clear(),
        Ink.RGBColor rgb => new Ink.RGBColor(rgb.RedLevel, rgb.GreenLevel, rgb.BlueLevel)
    };

    internal static Swatch Sample() =>
        new(Finish.HighGloss, "film", [new Ink.Clear(), new Ink.RGBColor(2, 3, 4)], null);
}
