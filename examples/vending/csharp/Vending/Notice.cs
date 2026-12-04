namespace Vending;

/// <summary>An item from this slot was sold.</summary>
public sealed record Sold(int Slot);

/// <summary>The last item in this slot has just been sold.</summary>
public sealed record SoldOut(int Slot);

/// <summary>The "exact change only" light has just gone on or off.</summary>
public sealed record ExactChangeLight(bool On);

/// <summary>Something the machine announces to whoever is listening.</summary>
public union Notice(Sold, SoldOut, ExactChangeLight);
