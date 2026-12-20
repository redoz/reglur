use reglur_driver::{Json, Run, Session};
use river::north::{Driver, Gate, Reading, FINGERPRINT, serve, session};

struct Station;

impl Driver for Station {
    fn set_gate(&mut self, gate: Gate) -> Reading {
        Reading { gate, level: 7 }
    }

    fn announced(&mut self) -> Vec<String> {
        Vec::new()
    }
}

fn main() -> std::process::ExitCode {
    let action = Json::parse(r#"{"setGate":{"gate":"closed"}}"#).unwrap();
    let report = session(Station).perform(&action, true, None).unwrap();
    assert_eq!(report.returned.get("level"), Some(&Json::Number(7)));
    assert!(report.announced.is_empty() && report.sightings.is_empty());
    assert!(!FINGERPRINT.is_empty());
    serve(|run: &Run| {
        assert_eq!(run.scenario(), "Flood");
        Station
    })
}
