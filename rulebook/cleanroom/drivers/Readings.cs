namespace Sample.Rulebook;

internal static class Readings
{
    internal static Station Copy(Station item)
    {
        TaggedOfStringBool sensor = item.Sensor.Readings;
        return new Station(
            new SeriesOfListNat(item.History.Readings),
            new SeriesOfOptionNat(item.Latest.Readings),
            new SeriesOfTaggedOfStringBool(new TaggedOfStringBool(sensor.Key, sensor.Value)));
    }
}
