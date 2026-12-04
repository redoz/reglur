using System.Text.Json.Serialization;

namespace Vending;

/// <summary>A machine's state, as it is written to a file.</summary>
internal sealed record Saved(int[] Stock, int Nickels, int Dimes, int Quarters, int Credit, int Takings);

[JsonSerializable(typeof(Saved))]
internal sealed partial class SavedJson : JsonSerializerContext;
