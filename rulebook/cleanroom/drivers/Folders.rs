use sample::{ContentsOfEntry, Entry, ShortcutOfEntry};

fn folder(children: Vec<Entry>) -> Entry {
    Entry::Folder {
        items: ContentsOfEntry { children },
    }
}

fn link(target: Option<Entry>) -> Entry {
    Entry::Link {
        destination: Box::new(ShortcutOfEntry {
            target: target.map(Box::new),
        }),
    }
}

pub fn copy(index: u32) -> Entry {
    match index {
        1 => link(None),
        2 => folder(vec![link(Some(folder(vec![]))), link(None)]),
        _ => folder(vec![]),
    }
}
