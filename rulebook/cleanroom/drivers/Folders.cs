namespace Sample.Rulebook;

internal static class Folders
{
    internal static Entry Copy(int index)
    {
        Entry empty = new Entry.Folder(new ContentsOfEntry([]));
        Entry broken = new Entry.Link(new ShortcutOfEntry(null));
        return index switch
        {
            1 => broken,
            2 => new Entry.Folder(new ContentsOfEntry([
                new Entry.Link(new ShortcutOfEntry(empty)), broken])),
            _ => empty
        };
    }
}
