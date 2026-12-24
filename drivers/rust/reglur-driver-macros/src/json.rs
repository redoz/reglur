//! A small JSON value with a parser and a compact printer.
//!
//! This file is compiled into two crates: `reglur-driver-macros`, which reads
//! the vocabulary file with it, and `reglur-driver`, which includes it by path
//! and speaks to the runner with it.

use std::fmt;

/// How deeply arrays and objects may be nested before the parser gives up.
const DEEPEST: usize = 128;

/// A JSON value.
///
/// Numbers are whole numbers only. An object keeps its entries in the order
/// they were written, and two objects are equal only if their entries are in
/// the same order; use [`Json::get`] to look an entry up whatever the order.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Json {
    Null,
    Bool(bool),
    Number(i64),
    String(String),
    Array(Vec<Json>),
    Object(Vec<(String, Json)>),
}

impl Json {
    /// Reads one JSON value. Nothing but white space may surround it.
    ///
    /// The error says what is wrong and where. Numbers with a fraction or an
    /// exponent, and objects that repeat a key, are errors.
    pub fn parse(text: &str) -> Result<Json, String> {
        let mut parser = Parser { text, at: 0 };
        parser.skip_space();
        let value = parser.value(0)?;
        parser.skip_space();
        if parser.at < text.len() {
            return Err(parser.problem("something follows the value"));
        }
        Ok(value)
    }

    /// An object with these entries, in this order.
    pub fn object<'a>(entries: impl IntoIterator<Item = (&'a str, Json)>) -> Json {
        Json::Object(
            entries
                .into_iter()
                .map(|(key, value)| (key.to_string(), value))
                .collect(),
        )
    }

    /// The entry of an object with this key. `None` if there is no such entry
    /// or this is not an object.
    pub fn get(&self, key: &str) -> Option<&Json> {
        match self {
            Json::Object(entries) => entries
                .iter()
                .find(|(name, _)| name == key)
                .map(|(_, value)| value),
            _ => None,
        }
    }
}

/// Prints the value on one line with no spaces.
impl fmt::Display for Json {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Json::Null => out.write_str("null"),
            Json::Bool(value) => write!(out, "{value}"),
            Json::Number(value) => write!(out, "{value}"),
            Json::String(value) => write_string(out, value),
            Json::Array(items) => {
                out.write_str("[")?;
                for (index, item) in items.iter().enumerate() {
                    if index > 0 {
                        out.write_str(",")?;
                    }
                    write!(out, "{item}")?;
                }
                out.write_str("]")
            }
            Json::Object(entries) => {
                out.write_str("{")?;
                for (index, (key, value)) in entries.iter().enumerate() {
                    if index > 0 {
                        out.write_str(",")?;
                    }
                    write_string(out, key)?;
                    write!(out, ":{value}")?;
                }
                out.write_str("}")
            }
        }
    }
}

fn write_string(out: &mut fmt::Formatter<'_>, text: &str) -> fmt::Result {
    out.write_str("\"")?;
    for character in text.chars() {
        match character {
            '"' => out.write_str("\\\"")?,
            '\\' => out.write_str("\\\\")?,
            '\n' => out.write_str("\\n")?,
            '\r' => out.write_str("\\r")?,
            '\t' => out.write_str("\\t")?,
            control if control < ' ' => write!(out, "\\u{:04x}", control as u32)?,
            other => write!(out, "{other}")?,
        }
    }
    out.write_str("\"")
}

struct Parser<'a> {
    text: &'a str,
    /// How many bytes of `text` have been read.
    at: usize,
}

impl Parser<'_> {
    fn peek(&self) -> Option<u8> {
        self.text.as_bytes().get(self.at).copied()
    }

    fn problem(&self, what: &str) -> String {
        let before = &self.text.as_bytes()[..self.at];
        let line = before.iter().filter(|&&byte| byte == b'\n').count() + 1;
        let line_start = before
            .iter()
            .rposition(|&byte| byte == b'\n')
            .map_or(0, |newline| newline + 1);
        // Counts characters, not bytes: the bytes that continue a character
        // all look like 10xxxxxx.
        let column = before[line_start..]
            .iter()
            .filter(|&&byte| byte & 0xC0 != 0x80)
            .count()
            + 1;
        format!("{what} at line {line}, column {column}")
    }

    fn skip_space(&mut self) {
        while let Some(b' ' | b'\t' | b'\n' | b'\r') = self.peek() {
            self.at += 1;
        }
    }

    fn value(&mut self, depth: usize) -> Result<Json, String> {
        match self.peek() {
            Some(b'n') => self.word("null", Json::Null),
            Some(b't') => self.word("true", Json::Bool(true)),
            Some(b'f') => self.word("false", Json::Bool(false)),
            Some(b'"') => self.string().map(Json::String),
            Some(b'-' | b'0'..=b'9') => self.number(),
            Some(b'[' | b'{') if depth == DEEPEST => Err(self.problem("too deeply nested")),
            Some(b'[') => self.array(depth),
            Some(b'{') => self.object(depth),
            Some(_) => Err(self.problem("expected a value")),
            None => Err(self.problem("the text ends where a value should be")),
        }
    }

    fn word(&mut self, word: &str, value: Json) -> Result<Json, String> {
        if self.text.as_bytes()[self.at..].starts_with(word.as_bytes()) {
            self.at += word.len();
            Ok(value)
        } else {
            Err(self.problem("expected a value"))
        }
    }

    fn number(&mut self) -> Result<Json, String> {
        let start = self.at;
        if self.peek() == Some(b'-') {
            self.at += 1;
        }
        let digits = self.at;
        while let Some(b'0'..=b'9') = self.peek() {
            self.at += 1;
        }
        if self.at == digits {
            return Err(self.problem("expected a digit"));
        }
        if self.at - digits > 1 && self.text.as_bytes()[digits] == b'0' {
            return Err(self.problem("a number must not start with a 0"));
        }
        if let Some(b'.' | b'e' | b'E') = self.peek() {
            return Err(self.problem("only whole numbers are understood"));
        }
        self.text[start..self.at]
            .parse()
            .map(Json::Number)
            .map_err(|_| self.problem("the number is too large"))
    }

    fn string(&mut self) -> Result<String, String> {
        self.at += 1;
        let mut value = String::new();
        loop {
            let start = self.at;
            while self
                .peek()
                .is_some_and(|byte| byte != b'"' && byte != b'\\' && byte >= b' ')
            {
                self.at += 1;
            }
            // Both ends are next to an ASCII character, so neither can split
            // a longer one.
            value.push_str(&self.text[start..self.at]);
            match self.peek() {
                Some(b'"') => {
                    self.at += 1;
                    return Ok(value);
                }
                Some(b'\\') => {
                    self.at += 1;
                    value.push(self.escape()?);
                }
                Some(_) => return Err(self.problem("a control character in a string")),
                None => return Err(self.problem("the text ends inside a string")),
            }
        }
    }

    /// Reads what follows a backslash.
    fn escape(&mut self) -> Result<char, String> {
        let character = match self.peek() {
            Some(b'"') => '"',
            Some(b'\\') => '\\',
            Some(b'/') => '/',
            Some(b'b') => '\u{8}',
            Some(b'f') => '\u{c}',
            Some(b'n') => '\n',
            Some(b'r') => '\r',
            Some(b't') => '\t',
            Some(b'u') => {
                self.at += 1;
                return self.unicode_escape();
            }
            Some(_) => return Err(self.problem("an escape that JSON does not have")),
            None => return Err(self.problem("the text ends inside a string")),
        };
        self.at += 1;
        Ok(character)
    }

    /// Reads what follows `\u`: four hex digits, and a second `\uXXXX` when
    /// the first is the first half of a surrogate pair.
    fn unicode_escape(&mut self) -> Result<char, String> {
        let first = self.four_hex_digits()?;
        let code = if (0xD800..0xDC00).contains(&first) {
            if !self.text.as_bytes()[self.at..].starts_with(b"\\u") {
                return Err(self.problem("half of a surrogate pair"));
            }
            self.at += 2;
            let second = self.four_hex_digits()?;
            if !(0xDC00..0xE000).contains(&second) {
                return Err(self.problem("half of a surrogate pair"));
            }
            0x10000 + ((first - 0xD800) << 10) + (second - 0xDC00)
        } else {
            first
        };
        char::from_u32(code).ok_or_else(|| self.problem("half of a surrogate pair"))
    }

    fn four_hex_digits(&mut self) -> Result<u32, String> {
        let digits = self
            .text
            .get(self.at..self.at + 4)
            .filter(|digits| digits.bytes().all(|digit| digit.is_ascii_hexdigit()))
            .ok_or_else(|| self.problem("expected four hex digits"))?;
        self.at += 4;
        Ok(u32::from_str_radix(digits, 16).expect("four hex digits"))
    }

    fn array(&mut self, depth: usize) -> Result<Json, String> {
        self.at += 1;
        let mut items = Vec::new();
        self.skip_space();
        if self.peek() == Some(b']') {
            self.at += 1;
            return Ok(Json::Array(items));
        }
        loop {
            self.skip_space();
            items.push(self.value(depth + 1)?);
            self.skip_space();
            match self.peek() {
                Some(b',') => self.at += 1,
                Some(b']') => {
                    self.at += 1;
                    return Ok(Json::Array(items));
                }
                _ => return Err(self.problem("expected , or ]")),
            }
        }
    }

    fn object(&mut self, depth: usize) -> Result<Json, String> {
        self.at += 1;
        let mut entries: Vec<(String, Json)> = Vec::new();
        self.skip_space();
        if self.peek() == Some(b'}') {
            self.at += 1;
            return Ok(Json::Object(entries));
        }
        loop {
            self.skip_space();
            if self.peek() != Some(b'"') {
                return Err(self.problem("expected a key in quotes"));
            }
            let key_at = self.at;
            let key = self.string()?;
            if entries.iter().any(|(earlier, _)| *earlier == key) {
                self.at = key_at;
                return Err(self.problem("a key that this object already has"));
            }
            self.skip_space();
            if self.peek() != Some(b':') {
                return Err(self.problem("expected :"));
            }
            self.at += 1;
            self.skip_space();
            entries.push((key, self.value(depth + 1)?));
            self.skip_space();
            match self.peek() {
                Some(b',') => self.at += 1,
                Some(b'}') => {
                    self.at += 1;
                    return Ok(Json::Object(entries));
                }
                _ => return Err(self.problem("expected , or }")),
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn text(value: &str) -> Json {
        Json::String(value.to_string())
    }

    #[test]
    fn reads_every_kind_of_value() {
        assert_eq!(Json::parse("null"), Ok(Json::Null));
        assert_eq!(Json::parse("true"), Ok(Json::Bool(true)));
        assert_eq!(Json::parse("false"), Ok(Json::Bool(false)));
        assert_eq!(Json::parse("0"), Ok(Json::Number(0)));
        assert_eq!(Json::parse("\"dime\""), Ok(text("dime")));
        assert_eq!(Json::parse("[]"), Ok(Json::Array(vec![])));
        assert_eq!(Json::parse("{}"), Ok(Json::Object(vec![])));
        assert_eq!(
            Json::parse("[1, [true, null], \"x\"]"),
            Ok(Json::Array(vec![
                Json::Number(1),
                Json::Array(vec![Json::Bool(true), Json::Null]),
                text("x"),
            ]))
        );
        assert_eq!(
            Json::parse("{\"insert\": {\"coin\": \"dime\"}}"),
            Ok(Json::object([(
                "insert",
                Json::object([("coin", text("dime"))])
            )]))
        );
    }

    #[test]
    fn reads_whole_numbers_of_either_sign() {
        assert_eq!(Json::parse("42"), Ok(Json::Number(42)));
        assert_eq!(Json::parse("-42"), Ok(Json::Number(-42)));
        assert_eq!(Json::parse("-0"), Ok(Json::Number(0)));
        assert_eq!(
            Json::parse("9223372036854775807"),
            Ok(Json::Number(i64::MAX))
        );
        assert_eq!(
            Json::parse("-9223372036854775808"),
            Ok(Json::Number(i64::MIN))
        );
    }

    #[test]
    fn refuses_numbers_it_cannot_hold() {
        for bad in ["1.5", "1e3", "2E2", "9223372036854775808", "01", "-", "+1"] {
            assert!(Json::parse(bad).is_err(), "{bad}");
        }
        assert_eq!(
            Json::parse("[1.5]"),
            Err("only whole numbers are understood at line 1, column 3".to_string())
        );
    }

    #[test]
    fn white_space_may_go_anywhere_between_values() {
        assert_eq!(
            Json::parse(" \t\r\n{ \"a\" :\n[ 1 , 2 ] ,\"b\":null } \r\n"),
            Ok(Json::object([
                ("a", Json::Array(vec![Json::Number(1), Json::Number(2)])),
                ("b", Json::Null),
            ]))
        );
    }

    #[test]
    fn reads_every_escape() {
        assert_eq!(
            Json::parse(r#""\" \\ \/ \b \f \n \r \t""#),
            Ok(text("\" \\ / \u{8} \u{c} \n \r \t"))
        );
        assert_eq!(Json::parse(r#""\u0041\u00e9\u00C9""#), Ok(text("AéÉ")));
        assert_eq!(Json::parse(r#""\ud83d\ude00""#), Ok(text("😀")));
        assert_eq!(Json::parse("\"þú 😀\""), Ok(text("þú 😀")));
    }

    #[test]
    fn refuses_broken_strings() {
        let broken = [
            r#""abc"#,
            r#""\x""#,
            r#""\u12""#,
            r#""\u12g4""#,
            r#""\u+123""#,
            r#""\ud83d""#,
            r#""\ud83d\u0041""#,
            r#""\ude00""#,
            "\"a\nb\"",
            r#""\"#,
        ];
        for bad in broken {
            assert!(Json::parse(bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn refuses_text_that_is_not_one_value() {
        let broken = [
            "",
            "  ",
            "nul",
            "truefalse",
            "1 2",
            "[1,]",
            "[1 2]",
            "[",
            "{\"a\"}",
            "{\"a\":}",
            "{\"a\":1,}",
            "{a:1}",
            "{\"a\":1",
            "'a'",
        ];
        for bad in broken {
            assert!(Json::parse(bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn refuses_an_object_that_repeats_a_key() {
        assert_eq!(
            Json::parse("{\"a\": 1, \"a\": 2}"),
            Err("a key that this object already has at line 1, column 10".to_string())
        );
    }

    #[test]
    fn says_where_the_problem_is() {
        assert_eq!(
            Json::parse("{\n  \"a\": 1,\n  \"b\": ?\n}"),
            Err("expected a value at line 3, column 8".to_string())
        );
        assert_eq!(
            Json::parse("[\"þ\", ?]"),
            Err("expected a value at line 1, column 7".to_string())
        );
    }

    #[test]
    fn refuses_nesting_without_end_instead_of_crashing() {
        let deep = "[".repeat(100_000);
        assert!(Json::parse(&deep).unwrap_err().starts_with("too deeply"));

        let allowed = format!("{}{}", "[".repeat(DEEPEST), "]".repeat(DEEPEST));
        assert!(Json::parse(&allowed).is_ok());
    }

    #[test]
    fn looks_entries_up_whatever_their_order() {
        let one = Json::parse("{\"action\": \"cancel\", \"thorough\": true}").unwrap();
        let other = Json::parse("{\"thorough\": true, \"action\": \"cancel\"}").unwrap();
        for object in [one, other] {
            assert_eq!(object.get("action"), Some(&text("cancel")));
            assert_eq!(object.get("thorough"), Some(&Json::Bool(true)));
            assert_eq!(object.get("missing"), None);
        }
        assert_eq!(Json::Number(1).get("action"), None);
    }

    #[test]
    fn prints_compactly() {
        let value = Json::object([
            ("returned", text("accepted")),
            ("announced", Json::Array(vec![])),
            (
                "numbers",
                Json::Array(vec![Json::Number(-7), Json::Number(0), Json::Number(12)]),
            ),
            ("flags", Json::Array(vec![Json::Bool(true), Json::Null])),
            ("empty", Json::Object(vec![])),
        ]);
        assert_eq!(
            value.to_string(),
            r#"{"returned":"accepted","announced":[],"numbers":[-7,0,12],"flags":[true,null],"empty":{}}"#
        );
    }

    #[test]
    fn prints_strings_so_that_they_stay_on_one_line() {
        assert_eq!(
            text("a \"b\" \\ \n \r \t \u{1} \u{1f} é 😀").to_string(),
            r#""a \"b\" \\ \n \r \t \u0001 \u001f é 😀""#
        );
        assert_eq!(
            Json::object([("a\"b", Json::Null)]).to_string(),
            r#"{"a\"b":null}"#
        );
    }

    #[test]
    fn what_is_printed_reads_back_the_same() {
        let value = Json::object([
            ("text", text("line one\nline \"two\" \\ \u{0} \u{7f} þ 😀")),
            ("number", Json::Number(i64::MIN)),
            (
                "list",
                Json::Array(vec![Json::Null, Json::Bool(false), Json::Object(vec![])]),
            ),
        ]);
        assert_eq!(Json::parse(&value.to_string()), Ok(value));
    }
}
