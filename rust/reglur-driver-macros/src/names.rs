//! Turning the names in a vocabulary file into Rust names.

/// Words that cannot be used as a name without `r#` in some edition of Rust.
const KEYWORDS: &[&str] = &[
    "abstract", "as", "async", "await", "become", "box", "break", "const", "continue", "do", "dyn",
    "else", "enum", "extern", "false", "final", "fn", "for", "gen", "if", "impl", "in", "let",
    "loop", "macro", "match", "mod", "move", "mut", "override", "priv", "pub", "ref", "return",
    "static", "struct", "trait", "true", "try", "type", "typeof", "unsafe", "unsized", "use",
    "virtual", "where", "while", "yield",
];

/// Words that cannot be used as a name even with `r#`.
const NEVER_NAMES: &[&str] = &["self", "Self", "super", "crate"];

/// The name of a field, an input or a method: `collectCoins` becomes
/// `collect_coins`, and `type` becomes `r#type`.
pub fn field(name: &str) -> Result<String, String> {
    identifier(name, snake_case(name))
}

/// The name of a case of a choice: `soldOut` becomes `SoldOut`.
pub fn variant(name: &str) -> Result<String, String> {
    identifier(name, pascal_case(name))
}

/// The name of a type, which is used as it is in the file.
pub fn type_name(name: &str) -> Result<String, String> {
    identifier(name, name.to_string())
}

fn identifier(original: &str, name: String) -> Result<String, String> {
    let mut characters = name.chars();
    let starts_well = characters
        .next()
        .is_some_and(|first| first == '_' || first.is_alphabetic());
    let continues_well = characters.all(|rest| rest == '_' || rest.is_alphanumeric());
    if !starts_well || !continues_well || name == "_" {
        return Err(format!(
            "the name {original:?} cannot be made into a Rust name"
        ));
    }
    Ok(if NEVER_NAMES.contains(&name.as_str()) {
        format!("{name}_")
    } else if KEYWORDS.contains(&name.as_str()) {
        format!("r#{name}")
    } else {
        name
    })
}

fn snake_case(name: &str) -> String {
    let characters: Vec<char> = name.chars().collect();
    let mut snake = String::new();
    for (index, &character) in characters.iter().enumerate() {
        if character.is_uppercase() && index > 0 {
            let before = characters[index - 1];
            let ends_a_word = before.is_lowercase() || before.is_numeric();
            // The S of `HTTPServer`.
            let ends_capitals = before.is_uppercase()
                && characters
                    .get(index + 1)
                    .is_some_and(|after| after.is_lowercase());
            if ends_a_word || ends_capitals {
                snake.push('_');
            }
        }
        snake.extend(character.to_lowercase());
    }
    snake
}

fn pascal_case(name: &str) -> String {
    let mut pascal = String::new();
    for word in name.split('_') {
        let mut characters = word.chars();
        if let Some(first) = characters.next() {
            pascal.extend(first.to_uppercase());
            pascal.push_str(characters.as_str());
        }
    }
    pascal
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fields_are_in_snake_case() {
        for (name, expected) in [
            ("coin", "coin"),
            ("collectCoins", "collect_coins"),
            ("exactChangeOnly", "exact_change_only"),
            ("afterPowerCut", "after_power_cut"),
            ("already_snake", "already_snake"),
            ("Display", "display"),
            ("HTTPServer", "http_server"),
            ("slot2Count", "slot2_count"),
            ("x", "x"),
            ("þakkaÞér", "þakka_þér"),
        ] {
            assert_eq!(field(name).as_deref(), Ok(expected), "{name}");
        }
    }

    #[test]
    fn variants_are_in_pascal_case() {
        for (name, expected) in [
            ("accepted", "Accepted"),
            ("soldOut", "SoldOut"),
            ("sold_out", "SoldOut"),
            ("AlreadyPascal", "AlreadyPascal"),
            ("exactChangeLight", "ExactChangeLight"),
            ("x", "X"),
        ] {
            assert_eq!(variant(name).as_deref(), Ok(expected), "{name}");
        }
    }

    #[test]
    fn keywords_are_escaped() {
        assert_eq!(field("type").as_deref(), Ok("r#type"));
        assert_eq!(field("move").as_deref(), Ok("r#move"));
        assert_eq!(field("gen").as_deref(), Ok("r#gen"));
        assert_eq!(field("self").as_deref(), Ok("self_"));
        assert_eq!(field("Self").as_deref(), Ok("self_"));
        assert_eq!(field("crate").as_deref(), Ok("crate_"));
        assert_eq!(variant("self").as_deref(), Ok("Self_"));
        assert_eq!(type_name("Self").as_deref(), Ok("Self_"));
        assert_eq!(type_name("Coin").as_deref(), Ok("Coin"));
    }

    #[test]
    fn names_rust_cannot_spell_are_refused() {
        for bad in ["", "insert'", "has space", "2fast", "a.b", "a-b", "_"] {
            let problem = variant(bad).unwrap_err();
            assert!(problem.contains(&format!("{bad:?}")), "{problem}");
        }
        assert!(field("ok?").is_err());
        assert!(type_name("Vending.Coin").is_err());
    }
}
