using System;
using System.Collections.Generic;
using System.Linq;
using System.Text;
using System.Text.Json;
using System.Text.Json.Nodes;

namespace Sample.Rulebook;

internal static partial class Codec
{
    private static int Natural(int n) => n >= 0 ? n : throw new JsonException("negative natural");

    private static string Text(JsonElement node) => node.GetString() ?? throw new JsonException("null text");

    private static JsonElement Object(JsonElement value)
    {
        if (value.ValueKind != JsonValueKind.Object) throw new JsonException("expected an object");
        return value;
    }

    private static (string, JsonElement) Choice(JsonElement node)
    {
        if (node.ValueKind == JsonValueKind.String) return (Text(node), default);
        var properties = Object(node).EnumerateObject();
        if (!properties.MoveNext()) throw new JsonException("empty choice");
        var tag = properties.Current;
        if (properties.MoveNext()) throw new JsonException("multiple tags");
        return (tag.Name, Object(tag.Value));
    }

    private static IReadOnlyList<T> ReadList<T>(JsonElement node, Func<JsonElement, T> read) =>
        node.EnumerateArray().Select(read).ToArray();

    private static JsonArray WriteList<T>(IReadOnlyList<T> values, Func<T, JsonNode?> write) =>
        new(values.Select(write).ToArray());

    private static void CheckTokens(JsonElement node)
    {
        if (node.ValueKind == JsonValueKind.Number) _ = node.GetInt64();
        if (node.ValueKind == JsonValueKind.String) _ = node.GetString();
        if (node.ValueKind == JsonValueKind.Array)
            foreach (var item in node.EnumerateArray()) CheckTokens(item);
        if (node.ValueKind == JsonValueKind.Object)
            foreach (var item in node.EnumerateObject())
            {
                _ = item.Name;
                CheckTokens(item.Value);
            }
    }

    private static JsonElement Parse(string line)
    {
        var node = JsonElement.Parse(line, new JsonDocumentOptions { AllowDuplicateProperties = false, MaxDepth = 128 });
        CheckTokens(node);
        return node;
    }

#if !DRIVER
    public static void Main()
    {
        Console.InputEncoding = new UTF8Encoding(false, true);
        Console.OutputEncoding = new UTF8Encoding(false, true);
        while (Console.ReadLine() is { } line)
        {
            try
            {
                Console.WriteLine(RoundTrip(Parse(line)).ToJsonString());
            }
            catch (Exception e) when (e is JsonException or InvalidOperationException or
                                      KeyNotFoundException or FormatException or ArgumentException)
            {
                Console.WriteLine("invalid");
            }
        }
    }
#endif
}
