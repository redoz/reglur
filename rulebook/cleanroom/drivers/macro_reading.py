"""First predictions from moduleExports in the 332-entry edition."""

# Interpret "single string literal" using Rust literal semantics.
arguments = {
    '': 'syntax', '123': 'syntax', 'PATH': 'syntax', 'b"rain"': 'syntax',
    '("rain")': 'syntax', '"rain",': 'syntax', '"rain","missing"': 'syntax',
    'concat!("ra","in")': 'syntax', '"missing", 0': 'syntax',
    '"rain"': 'ok', 'r"rain"': 'ok', 'r##"rain"##': 'ok',
    r'"r\x61in"': 'ok', r'"r\u{61}in"': 'ok', '"rain"suffix': 'syntax',
    '"missing"': 'read', '""': 'read', '"folder"': 'read', '"binary"': 'read',
    '"broken"': 'json', '"empty"': 'json', '"shape"': 'vocabulary',
    '"wrong"': 'vocabulary', '"clash"': 'vocabulary',
}
