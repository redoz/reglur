"""First reading of dispatch, sessionCalls and moduleExports in the 330-entry edition."""

# No custom entry point was named. Try a stream variant of the generated serve.
caller = """use reglur_driver::{Json, Performed, Run, Session};
struct Counter(i64);
impl Session for Counter {
    fn perform(&mut self, _: &Json, _: bool, _: Option<std::time::Duration>)
        -> Result<Performed,String> {
        self.0 += 1;
        Ok(Performed { returned: Json::Number(self.0), announced: vec![], sightings: vec![] })
    }
}
fn main() -> Result<(),String> {
    let input = b"{\\"start\\":{\\"run\\":\\"r\\",\\"scenario\\":\\"Count\\"}}\\n";
    let mut output = Vec::new();
    reglur_driver::serve(&input[..], &mut output, "meter", |_: &Run| Counter(0))?;
    assert_eq!(output, b"\\"started\\"\\n");
    Ok(())
}
"""

predictions = {
    "empty": "ok", "unterminated": "ok", "stop followed by junk": "ok",
    "malformed": "error", "read failure": "error", "write failure": "error",
    "flush failure": "error", "callback error": "error", "callback panic": "error",
    "factory panic": "error", "flush per reply": True,
}
