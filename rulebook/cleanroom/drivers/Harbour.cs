namespace Sample.Rulebook;

internal static class Harbour
{
    internal static Ferð Copy(Ferð trip) => new(
        trip.Áfangastaður switch
        {
            Átt.Norður => new Átt.Norður(),
            Átt.Suður(var höfn) => new Átt.Suður(höfn)
        },
        trip.Fjöldi,
        trip.ΓραμμήID,
        trip.港);
}
