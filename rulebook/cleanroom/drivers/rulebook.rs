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
    match expand(input) {
        Ok(items) => items,
        Err(reason) => {
            let message = format!("rulebook!: {reason}");
            format!("::core::compile_error!({message:?});")
                .parse()
                .unwrap()
        }
    }
}

fn expand(input: TokenStream) -> Result<TokenStream, String> {
    let tokens = input.into_iter().collect::<Vec<_>>();
    let relative = match tokens.as_slice() {
        [TokenTree::Literal(token)] => path_text(&token.to_string()),
        _ => None,
    }
    .ok_or("expected one quoted vocabulary path relative to Cargo.toml")?;
    let folder = std::env::var("CARGO_MANIFEST_DIR")
        .map_err(|_| "build with Cargo to set CARGO_MANIFEST_DIR")?;
    let path = PathBuf::from(folder).join(relative);
    let result = Command::new(env!("READER_PYTHON"))
        .args(["-X", "utf8", "-B", env!("READER_SOURCE")])
        .arg(&path)
        .output()
        .map_err(|e| format!("cannot run vocabulary reader: {e}"))?;
    if !result.status.success() {
        return Err(String::from_utf8_lossy(&result.stderr).trim().to_owned());
    }
    let source = String::from_utf8(result.stdout).map_err(|e| e.to_string())?;
    format!("const _: &[u8] = ::core::include_bytes!({path:?});\n{source}")
        .parse()
        .map_err(|_| format!("invalid generated Rust for {}", path.display()))
}
