//! Cargo bridge to the independent vocabulary reader.
use proc_macro::{TokenStream, TokenTree};
use std::path::PathBuf;
use std::process::Command;

fn path_text(token: &str) -> Option<String> {
    let (prefix, quoted) = token.split_once('"')?;
    if let Some(hashes) = prefix.strip_prefix('r') {
        return quoted
            .strip_suffix(hashes)?
            .strip_suffix('"')
            .map(str::to_owned);
    }
    if !prefix.is_empty() {
        return None;
    }
    let mut chars = quoted.strip_suffix('"')?.chars();
    let mut path = String::new();
    while let Some(c) = chars.next() {
        if c != '\\' {
            path.push(c);
        } else {
            let escaped = chars.next()?;
            if !matches!(escaped, '\\' | '"') {
                return None;
            }
            path.push(escaped);
        }
    }
    Some(path)
}

#[proc_macro]
pub fn rulebook(input: TokenStream) -> TokenStream {
    let mut args = input.into_iter();
    let Some(TokenTree::Literal(literal)) = args.next() else {
        return "compile_error!(\"expected a vocabulary path\");"
            .parse()
            .unwrap();
    };
    let Some(relative) = path_text(&literal.to_string()) else {
        return "compile_error!(\"expected a string literal\");"
            .parse()
            .unwrap();
    };
    if args.next().is_some() {
        return "compile_error!(\"expected one path\");".parse().unwrap();
    }
    let path = PathBuf::from(std::env::var_os("CARGO_MANIFEST_DIR").unwrap()).join(relative);
    let result = Command::new(env!("READER_PYTHON"))
        .args(["-X", "utf8", "-B", env!("READER_SOURCE")])
        .arg(&path)
        .output()
        .expect("run the vocabulary reader");
    if !result.status.success() {
        let error = String::from_utf8_lossy(&result.stderr);
        return format!("compile_error!({error:?});").parse().unwrap();
    }
    let source = String::from_utf8(result.stdout).unwrap();
    format!("const _: &[u8] = include_bytes!({path:?});\n{source}")
        .parse()
        .expect("generated module")
}
