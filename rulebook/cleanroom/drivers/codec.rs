//! A JSON value reader and writer using only the Rust standard library.
use std::collections::BTreeMap;
use std::iter::Peekable;
use std::str::Chars;

pub type Result<T> = std::result::Result<T, &'static str>;
pub type Fields = BTreeMap<String, Json>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Json {
    Null,
    Bool(bool),
    Number(i64),
    String(String),
    Array(Vec<Json>),
    Object(Fields),
}

struct Parser<'a>(Peekable<Chars<'a>>);

impl Parser<'_> {
    fn spaces(&mut self) {
        while self
            .0
            .next_if(|c| matches!(c, ' ' | '\n' | '\t' | '\r'))
            .is_some()
        {}
    }

    fn take(&mut self, c: char) -> bool {
        self.0.next_if_eq(&c).is_some()
    }

    fn need(&mut self, c: char) -> Result<()> {
        self.take(c).then_some(()).ok_or("unexpected character")
    }

    fn hex(&mut self) -> Result<u16> {
        let mut unit = 0;
        for _ in 0..4 {
            let digit = self
                .0
                .next()
                .and_then(|c| c.to_digit(16))
                .ok_or("bad escape")?;
            unit = unit * 16 + digit as u16;
        }
        Ok(unit)
    }

    fn string(&mut self) -> Result<String> {
        self.need('"')?;
        let mut result = String::new();
        loop {
            match self.0.next().ok_or("unclosed string")? {
                '"' => return Ok(result),
                '\\' => match self.0.next().ok_or("incomplete escape")? {
                    c @ ('"' | '/' | '\\') => result.push(c),
                    'n' => result.push('\n'),
                    'r' => result.push('\r'),
                    't' => result.push('\t'),
                    'b' => result.push('\x08'),
                    'f' => result.push('\x0c'),
                    'u' => {
                        let high = self.hex()?;
                        let low = if (0xd800..=0xdbff).contains(&high) {
                            self.need('\\')?;
                            self.need('u')?;
                            Some(self.hex()?)
                        } else {
                            None
                        };
                        for ch in char::decode_utf16(std::iter::once(high).chain(low)) {
                            result.push(ch.map_err(|_| "bad surrogate")?);
                        }
                    }
                    _ => return Err("unknown escape"),
                },
                c if c < ' ' => return Err("control character"),
                c => result.push(c),
            }
        }
    }

    fn digits(&mut self, s: &mut String) -> Result<()> {
        let start = s.len();
        while let Some(c) = self.0.next_if(char::is_ascii_digit) {
            s.push(c);
        }
        (s.len() != start).then_some(()).ok_or("expected digit")
    }

    fn number(&mut self) -> Result<Json> {
        let mut s = String::new();
        if self.take('-') {
            s.push('-');
        }
        if self.take('0') {
            s.push('0');
        } else {
            self.digits(&mut s)?;
        }
        s.parse().map(Json::Number).map_err(|_| "invalid integer")
    }

    fn value(&mut self, depth: usize) -> Result<Json> {
        self.spaces();
        match self.0.peek().copied().ok_or("missing value")? {
            '[' | '{' if depth == 128 => Err("too deep"),
            '"' => Ok(Json::String(self.string()?)),
            '{' => {
                self.0.next();
                let mut fields = Fields::new();
                self.spaces();
                if !self.take('}') {
                    loop {
                        self.spaces();
                        let key = self.string()?;
                        self.spaces();
                        self.need(':')?;
                        if fields.insert(key, self.value(depth + 1)?).is_some() {
                            return Err("duplicate field");
                        }
                        self.spaces();
                        if self.take('}') {
                            break;
                        }
                        self.need(',')?;
                    }
                }
                Ok(Json::Object(fields))
            }
            '[' => {
                self.0.next();
                let mut items = vec![];
                self.spaces();
                if !self.take(']') {
                    loop {
                        items.push(self.value(depth + 1)?);
                        self.spaces();
                        if self.take(']') {
                            break;
                        }
                        self.need(',')?;
                    }
                }
                Ok(Json::Array(items))
            }
            c @ ('n' | 't' | 'f') => {
                let (word, value) = match c {
                    'n' => ("null", Json::Null),
                    't' => ("true", Json::Bool(true)),
                    _ => ("false", Json::Bool(false)),
                };
                for ch in word.chars() {
                    self.need(ch)?;
                }
                Ok(value)
            }
            _ => self.number(),
        }
    }
}

fn quoted(text: &str) -> String {
    let mut out = String::from("\"");
    for c in text.chars() {
        match c {
            '"' | '\\' => {
                out.push('\\');
                out.push(c);
            }
            c if c < ' ' => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

impl Json {
    pub fn parse(line: &str) -> std::result::Result<Self, String> {
        parse(line).map_err(String::from)
    }

    pub fn get(&self, key: &str) -> Option<&Self> {
        match self {
            Self::Object(fields) => fields.get(key),
            _ => None,
        }
    }

    fn render(&self) -> String {
        match self {
            Self::Null => "null".into(),
            Self::Bool(b) => b.to_string(),
            Self::Number(n) => n.to_string(),
            Self::String(s) => quoted(s),
            Self::Array(items) => format!(
                "[{}]",
                items.iter().map(Self::render).collect::<Vec<_>>().join(",")
            ),
            Self::Object(fields) => {
                let pairs = fields
                    .iter()
                    .map(|(k, v)| format!("{}:{}", quoted(k), v.render()));
                format!("{{{}}}", pairs.collect::<Vec<_>>().join(","))
            }
        }
    }

    pub fn field<T: Codec>(&self, key: &str) -> Result<T> {
        let Self::Object(fields) = self else {
            return Err("expected record");
        };
        T::read(fields.get(key).ok_or("missing field")?)
    }

    pub fn choice(&self) -> Result<(&str, Option<&Self>)> {
        match self {
            Self::String(tag) => Ok((tag, None)),
            Self::Object(fields) if fields.len() == 1 => {
                let (tag, body) = fields.first_key_value().ok_or("missing tag")?;
                Ok((tag, Some(body)))
            }
            _ => Err("expected one tag"),
        }
    }
}

pub trait Codec: Sized {
    fn read(value: &Json) -> Result<Self>;
    fn write(&self) -> Json;
}

impl Codec for String {
    fn read(value: &Json) -> Result<Self> {
        if let Json::String(text) = value {
            Ok(text.clone())
        } else {
            Err("expected text")
        }
    }
    fn write(&self) -> Json {
        Json::String(self.clone())
    }
}

impl Codec for bool {
    fn read(value: &Json) -> Result<Self> {
        if let Json::Bool(b) = value {
            Ok(*b)
        } else {
            Err("expected boolean")
        }
    }
    fn write(&self) -> Json {
        Json::Bool(*self)
    }
}

macro_rules! integer {
    ($ty:ty) => {
        impl Codec for $ty {
            fn read(value: &Json) -> Result<Self> {
                let Json::Number(number) = value else {
                    return Err("expected integer");
                };
                Self::try_from(*number).map_err(|_| "invalid integer")
            }
            fn write(&self) -> Json {
                Json::Number(i64::from(*self))
            }
        }
    };
}
integer!(i32);
integer!(u32);

impl<T: Codec> Codec for Box<T> {
    fn read(value: &Json) -> Result<Self> {
        T::read(value).map(Box::new)
    }

    fn write(&self) -> Json {
        self.as_ref().write()
    }
}

impl<T: Codec> Codec for Option<T> {
    fn read(value: &Json) -> Result<Self> {
        if matches!(value, Json::Null) {
            Ok(None)
        } else {
            T::read(value).map(Some)
        }
    }
    fn write(&self) -> Json {
        self.as_ref().map_or(Json::Null, Codec::write)
    }
}

impl<T: Codec> Codec for Vec<T> {
    fn read(value: &Json) -> Result<Self> {
        let Json::Array(items) = value else {
            return Err("expected list");
        };
        items.iter().map(T::read).collect()
    }
    fn write(&self) -> Json {
        Json::Array(self.iter().map(Codec::write).collect())
    }
}

fn parse(line: &str) -> Result<Json> {
    let mut parser = Parser(line.chars().peekable());
    let value = parser.value(0)?;
    parser.spaces();
    if parser.0.next().is_some() {
        return Err("trailing input");
    }
    Ok(value)
}
