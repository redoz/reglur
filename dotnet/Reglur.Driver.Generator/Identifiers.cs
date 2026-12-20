using System.Globalization;
using System.IO;
using System.Linq;

namespace Reglur.Driver.Generator;

/// <summary>Unicode 15.1 names in the C# basic multilingual plane.</summary>
internal static class Identifiers
{
    private static readonly char[] Kinds = new char[65536];
    private static readonly string?[] Upper = new string?[65536];

    static Identifiers()
    {
        using var reader = new StreamReader(typeof(Identifiers).Assembly.GetManifestResourceStream("identifiers.txt")!);
        while (reader.ReadLine() is { } line)
        {
            var fields = line.Split(' ');
            if (fields[2] == "X") continue;
            var start = Number(fields[0]);
            if (start > char.MaxValue) break;
            var end = Number(fields[1]);
            var mapping = fields[4].Split(',');
            for (var i = start; i <= end; i++)
            {
                Kinds[i] = fields[2][0];
                if (fields[4] != "0")
                {
                    Upper[i] = mapping.Length == 1
                        ? char.ConvertFromUtf32(i + Number(mapping[0]))
                        : string.Concat(mapping.Select(n => char.ConvertFromUtf32(Number(n))));
                }
            }
        }
    }

    private static int Number(string text) => int.Parse(text, CultureInfo.InvariantCulture);

    public static bool Valid(string name) =>
        name.Length != 0 && Kinds[name[0]] is not ('M' or 'D') &&
        name.All(c => Kinds[c] != '\0') && name.IsNormalized();

    public static string Capital(char c) => Upper[c] ?? c.ToString();
}
