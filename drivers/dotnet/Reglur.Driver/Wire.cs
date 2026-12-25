using System.Text.Json.Nodes;

namespace Reglur.Driver;

/// <summary>
/// Reads the simple values of the conversation out of JSON. The code generated from a rulebook's
/// vocabulary is built from these.
/// </summary>
public static class Wire
{
    /// <summary>A whole number, 0 or more.</summary>
    public static int Nat(JsonNode? node)
    {
        var number = Int(node);
        return number >= 0 ? number : throw new DriverException($"Expected a number that is 0 or more, got {number}.");
    }

    /// <summary>A whole number.</summary>
    public static int Int(JsonNode? node) =>
        node is JsonValue value && value.TryGetValue<int>(out var number)
            ? number
            : throw new DriverException($"Expected a whole number that fits in an int, got {Show(node)}.");

    public static long Int64(JsonNode? node) =>
        node is JsonValue value && value.TryGetValue<long>(out var number)
            ? number
            : throw new DriverException($"Expected a whole number that fits in a long, got {Show(node)}.");

    public static long Nat64(JsonNode? node)
    {
        var number = Int64(node);
        return number >= 0 ? number : throw new DriverException($"Expected a number that is 0 or more, got {number}.");
    }

    public static string Text(JsonNode? node) =>
        node is JsonValue value && value.TryGetValue<string>(out var text)
            ? text
            : throw new DriverException($"Expected text, got {Show(node)}.");

    public static bool Flag(JsonNode? node) =>
        node is JsonValue value && value.TryGetValue<bool>(out var flag)
            ? flag
            : throw new DriverException($"Expected true or false, got {Show(node)}.");

    public static IReadOnlyList<T> List<T>(JsonNode? node, Func<JsonNode?, T> item)
    {
        ArgumentNullException.ThrowIfNull(item);
        return node is JsonArray array
            ? [.. array.Select(item)]
            : throw new DriverException($"Expected a list, got {Show(node)}.");
    }

    /// <summary>One named part of a record, or of a case's fields.</summary>
    public static JsonNode? Field(JsonNode? node, string name) =>
        node is JsonObject parts && parts.TryGetPropertyValue(name, out var part)
            ? part
            : throw new DriverException($"Expected something with a '{name}', got {Show(node)}.");

    /// <summary>
    /// Which case of a choice this is, and its fields. A case with no fields travels as its name;
    /// a case with fields as an object whose only key is its name.
    /// </summary>
    public static (string Name, JsonNode? Fields) Case(JsonNode? node) => node switch
    {
        JsonValue => (Text(node), null),
        JsonObject { Count: 1 } single => (single.First().Key, single.First().Value),
        _ => throw new DriverException($"Expected one case of a choice, got {Show(node)}."),
    };

    public static JsonNode Node(int number) => JsonValue.Create(number);

    public static JsonNode Node(long number) => JsonValue.Create(number);

    public static JsonNode NaturalNode(long number) =>
        number >= 0 ? Node(number) : throw new DriverException($"Cannot write {number} as a natural number.");

    public static JsonNode NaturalNode(int number) =>
        number >= 0 ? Node(number) : throw new DriverException($"Cannot write {number} as a natural number.");

    public static JsonNode Node(bool flag) => JsonValue.Create(flag);

    public static JsonNode Node(string text) =>
        JsonValue.Create(text) ?? throw new ArgumentNullException(nameof(text));

    public static JsonNode Node<T>(IEnumerable<T> items, Func<T, JsonNode?> item)
    {
        ArgumentNullException.ThrowIfNull(items);
        ArgumentNullException.ThrowIfNull(item);
        return new JsonArray([.. items.Select(item)]);
    }

    /// <summary>What one observer reports.</summary>
    public static JsonObject Sighting(string observer, JsonNode? view) =>
        new() { ["observer"] = observer, ["view"] = view };

    private static string Show(JsonNode? node) => node?.ToJsonString() ?? "null";
}
