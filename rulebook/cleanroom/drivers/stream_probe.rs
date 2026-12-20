use reglur_driver::{converse, Json, Performed, Session};
use std::io::{self, BufReader, Read, Write};
use std::time::Duration;

struct Source<'a>(&'a [u8], bool);

impl Read for Source<'_> {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        if self.0.is_empty() && self.1 {
            return Err(io::Error::other("broken inlet"));
        }
        let n = self.0.read(&mut buf[..1])?;
        if n == 1 && buf[0] == b'\n' {
            println!("line");
        }
        Ok(n)
    }
}

struct Sink {
    bytes: Vec<u8>,
    fail_at: usize,
    fail_flush: usize,
    flushes: usize,
}

impl Write for Sink {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        if self.bytes.len() == self.fail_at {
            return Err(io::Error::other("broken outlet"));
        }
        let n = bytes.len().min(2).min(self.fail_at - self.bytes.len());
        self.bytes.extend_from_slice(&bytes[..n]);
        Ok(n)
    }

    fn flush(&mut self) -> io::Result<()> {
        assert_eq!(self.bytes.last(), Some(&b'\n'));
        println!("flush");
        self.flushes += 1;
        if self.flushes == self.fail_flush {
            return Err(io::Error::other("blocked outlet"));
        }
        Ok(())
    }
}

struct Counter;

impl Drop for Counter {
    fn drop(&mut self) {
        println!("drop");
    }
}

impl Session for Counter {
    fn perform(
        &mut self,
        action: &Json,
        thorough: bool,
        limit: Option<Duration>,
    ) -> Result<Performed, String> {
        println!("call {thorough} {limit:?}");
        if let Json::String(tag) = action {
            match tag.as_str() {
                "error" => return Err("dry tank".into()),
                "panic" => panic!("burst pipe"),
                "owned" => std::panic::panic_any(String::from("broken gauge")),
                "opaque" => std::panic::panic_any(13u32),
                _ => (),
            }
        }
        Ok(Performed {
            returned: action.clone(),
            announced: vec![],
            sightings: vec![],
        })
    }
}

fn main() {
    std::panic::set_hook(Box::new(|_| println!("hook")));
    let mode = std::env::args().nth(1).unwrap();
    let mut bytes = vec![];
    io::stdin().read_to_end(&mut bytes).unwrap();
    let input = BufReader::new(Source(&bytes, mode == "read"));
    let mut output = Sink {
        bytes: vec![],
        fail_at: mode.parse().unwrap_or(usize::MAX),
        fail_flush: if mode == "flush" { 2 } else { 0 },
        flushes: 0,
    };
    let mut starts = 0;
    let result = converse(
        "meter",
        |run| {
            starts += 1;
            println!("start {starts}");
            if run.id() == "bad" {
                panic!("factory unavailable");
            }
            Counter
        },
        input,
        &mut output,
    );
    println!("result {result:?}");
    println!("bytes {:?}", String::from_utf8(output.bytes).unwrap());
}
