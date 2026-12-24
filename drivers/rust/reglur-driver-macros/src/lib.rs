//! The `rulebook!` macro of `reglur-driver`.
//!
//! Depend on `reglur-driver` and write `reglur_driver::rulebook!("..")`: the
//! code this macro writes uses that crate by name.

use std::path::Path;

use proc_macro::{TokenStream, TokenTree};

use vocabulary::Vocabulary;

mod generate;
// The runtime crate compiles the same file and uses all of it.
#[allow(dead_code)]
mod json;
mod names;
mod unicode;
mod vocabulary;

const USAGE: &str = "rulebook! takes one thing: the path of a vocabulary file, in quotes, \
                     relative to the folder of the crate's Cargo.toml. \
                     For example: rulebook!(\"../vending.rulebook.json\")";

/// Generates everything a driver needs from a rulebook's vocabulary file.
///
/// ```text
/// reglur_driver::rulebook!("../vending.rulebook.json");
/// ```
///
/// The path is relative to the folder of the crate's `Cargo.toml`. The file
/// is read when the crate is compiled, and the crate is compiled again when
/// the file changes. Where the macro is used, it puts:
///
/// * A type for every entry under `types` in the file: a `struct` for a
///   record, an `enum` for a choice. A `nat` is a `u32`, an `int` an `i32`, a
///   list a `Vec` and an option an `Option`. A handle, which is a name that
///   the system under test chooses, is a `String`. Type names are the file's;
///   fields are in `snake_case` and cases in `PascalCase`.
/// * `trait Driver`, with a required method for every action, a required
///   method for every observer, and `announced` if the rulebook's actions
///   announce anything. A driver implements this trait by calling the system
///   under test. The trait also has `limit`, which a driver may leave out:
///   it is told how long the runner gives each step, before the action is
///   carried out. A driver whose calls into the system under test may block
///   uses that as their timeout.
/// * `fn serve<D: Driver>(start: impl FnMut(&reglur_driver::Run) -> D) -> ExitCode`,
///   which holds the conversation with the runner on standard input and
///   output. `start` makes a fresh system under test for the run it is
///   given. Return what `serve` returns from `main`.
/// * `fn session<D: Driver>(driver: D) -> impl reglur_driver::Session` and
///   `const FINGERPRINT: &str`, for holding the conversation somewhere else
///   with `reglur_driver::converse`.
///
/// A handle that the system under test never gave out arrives as text
/// beginning with `?`, such as `?booking-7`. Ask the system under test about
/// it as about any name it does not know.
///
/// The build fails, with a message that names the file, if the file is
/// missing, is not a vocabulary file of version 1, or uses a type or a name
/// that cannot be turned into Rust.
#[proc_macro]
pub fn rulebook(input: TokenStream) -> TokenStream {
    let code = expand(input).unwrap_or_else(|problem| compile_error(&problem));
    code.parse().unwrap_or_else(|_| {
        compile_error(
            "rulebook!: the generated code is not Rust. \
             This is a mistake in reglur-driver-macros.",
        )
        .parse()
        .expect("a compile_error! is Rust")
    })
}

fn compile_error(problem: &str) -> String {
    format!("::core::compile_error!({problem:?});")
}

fn expand(input: TokenStream) -> Result<String, String> {
    let mut input = input.into_iter();
    let relative = match (input.next(), input.next()) {
        (Some(TokenTree::Literal(literal)), None) => string_literal(&literal.to_string()),
        _ => None,
    }
    .ok_or(USAGE)?;
    let crate_folder = std::env::var("CARGO_MANIFEST_DIR")
        .map_err(|_| "rulebook!: CARGO_MANIFEST_DIR is not set. Build with cargo.")?;
    let path = Path::new(&crate_folder).join(relative);
    code_for(&std::path::absolute(&path).unwrap_or(path))
}

/// The code for the vocabulary file at `path`.
fn code_for(path: &Path) -> Result<String, String> {
    let shown = path.display();
    let text = std::fs::read_to_string(path).map_err(|problem| {
        format!("rulebook!: cannot read the vocabulary file {shown}: {problem}")
    })?;
    let code = Vocabulary::read(&text)
        .and_then(|vocabulary| generate::code(&vocabulary))
        .map_err(|problem| {
            format!("rulebook!: cannot use the vocabulary file {shown}: {problem}")
        })?;
    let path = path
        .to_str()
        .ok_or_else(|| format!("rulebook!: the path {shown} is not Unicode"))?;
    // Including the file makes cargo compile the crate again when it changes.
    Ok(format!(
        "const _: &[u8] = ::core::include_bytes!({path:?});\n{code}"
    ))
}

/// The text of a string literal, given as it is written in the source.
/// `None` if it is not a string literal, or has an escape other than `\\`
/// and `\"`.
fn string_literal(source: &str) -> Option<String> {
    if let Some(raw) = source.strip_prefix('r') {
        let quoted = raw.trim_start_matches('#');
        let closing = format!("\"{}", "#".repeat(raw.len() - quoted.len()));
        let text = quoted.strip_prefix('"')?.strip_suffix(&closing)?;
        return Some(text.to_string());
    }

    let mut text = String::new();
    let mut characters = source.strip_prefix('"')?.strip_suffix('"')?.chars();
    while let Some(character) = characters.next() {
        match character {
            '\\' => match characters.next()? {
                escaped @ ('\\' | '"') => text.push(escaped),
                _ => return None,
            },
            plain => text.push(plain),
        }
    }
    Some(text)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_the_path_out_of_a_string_literal() {
        for (source, expected) in [
            (r#""../x.rulebook.json""#, "../x.rulebook.json"),
            (r#""..\\x.rulebook.json""#, "..\\x.rulebook.json"),
            (r#""a \"b\"""#, "a \"b\""),
            (r###"r"..\x.json""###, "..\\x.json"),
            (r###"r#"a "b" c"#"###, "a \"b\" c"),
            (r#""""#, ""),
        ] {
            assert_eq!(
                string_literal(source).as_deref(),
                Some(expected),
                "{source}"
            );
        }
    }

    #[test]
    fn refuses_what_is_not_a_plain_string_literal() {
        for source in [
            "42",
            "'a'",
            r#"b"bytes""#,
            r#""a\nb""#,
            r#""a"suffix"#,
            "name",
        ] {
            assert_eq!(string_literal(source), None, "{source}");
        }
    }

    #[test]
    fn a_missing_file_is_named_in_the_error() {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("no-such.rulebook.json");
        let problem = code_for(&path).unwrap_err();
        assert!(
            problem.starts_with("rulebook!: cannot read the vocabulary file "),
            "{problem}"
        );
        assert!(problem.contains("no-such.rulebook.json"), "{problem}");
    }

    #[test]
    fn a_file_that_is_not_a_vocabulary_is_named_in_the_error() {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("Cargo.toml");
        let problem = code_for(&path).unwrap_err();
        assert!(
            problem.starts_with("rulebook!: cannot use the vocabulary file "),
            "{problem}"
        );
        assert!(
            problem.contains("Cargo.toml: it is not JSON: "),
            "{problem}"
        );
    }
}
