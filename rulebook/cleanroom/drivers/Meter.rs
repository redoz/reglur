use reglur_driver::{converse, Json, Performed, Session};
use std::time::Duration;

struct Meter(i64);

impl Session for Meter {
    fn perform(
        &mut self,
        action: &Json,
        thorough: bool,
        limit: Option<Duration>,
    ) -> Result<Performed, String> {
        if action != &Json::String("count".into()) {
            return Err("expected count".into());
        }
        assert!(thorough);
        assert_eq!(limit, Some(Duration::from_millis(50)));
        self.0 += 1;
        Ok(Performed {
            returned: Json::Number(self.0),
            announced: vec![],
            sightings: vec![],
        })
    }
}

fn main() -> Result<(), String> {
    let input = r#"{"start":{"run":"r","scenario":"Count"}}
{"perform":{"action":"count","thorough":true,"within":50}}
"stop"
unused"#;
    let mut requests = input.as_bytes();
    let mut replies = Vec::new();
    converse(
        "meter",
        |run| {
            assert_eq!(run.id(), "r");
            assert_eq!(run.scenario(), "Count");
            Meter(0)
        },
        &mut requests,
        &mut replies,
    )?;
    assert_eq!(requests, b"unused");
    let output = String::from_utf8(replies).unwrap();
    let mut lines = output.lines();
    assert_eq!(lines.next(), Some("\"started\""));
    assert_eq!(
        Json::parse(lines.next().unwrap())?,
        Json::parse(r#"{"performed":{"returned":1,"announced":[],"sightings":[]}}"#)?
    );
    assert_eq!(lines.next(), None);
    Ok(())
}
