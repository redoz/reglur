//! The code `rulebook!` generates for a vocabulary that uses every kind of
//! type, with some Rust keywords among its names, held to a conversation.

use reglur_driver::wire::{FromJson, ToJson};
use reglur_driver::{converse, Json};

reglur_driver::rulebook!("tests/vocabularies/token.rulebook.json");

/// The request that starts a run.
const START: &str = r#"{"start":{"scenario":"a scenario","run":"k7f3q2-014"}}"#;

/// A token that is moved along a line and remembers how.
#[derive(Default)]
struct Token {
    kind: String,
    nick_name: Option<String>,
    position: i32,
    trail: Vec<Vec<Direction>>,
    events: Vec<Event>,
}

impl Driver for Token {
    fn rename(&mut self, r#type: String, nick_name: Option<String>) -> Outcome {
        self.events.push(Event::Renamed {
            from: self.kind.clone(),
            to: r#type.clone(),
        });
        self.kind = r#type;
        self.nick_name = nick_name;
        Outcome::Done
    }

    fn r#move(&mut self, by: i32, path: Vec<Direction>) -> Outcome {
        if by == 0 {
            return Outcome::Refused {
                r#match: path.first().copied(),
            };
        }
        self.position += by;
        self.trail.push(path.clone());
        Outcome::MovedTo {
            position: self.position,
            via: path,
        }
    }

    fn reset(&mut self) -> Outcome {
        *self = Token {
            events: vec![Event::WasReset],
            ..Token::default()
        };
        Outcome::Done
    }

    fn status_line(&mut self) -> Status {
        Status {
            r#type: self.kind.clone(),
            nick_name: self.nick_name.clone(),
            position: self.position,
            is_home: self.position == 0,
        }
    }

    fn full_audit(&mut self) -> Audit {
        Audit {
            status: self.status_line(),
            moves: self.trail.len() as u32,
            trail: self.trail.clone(),
        }
    }

    fn announced(&mut self) -> Vec<Event> {
        std::mem::take(&mut self.events)
    }
}

/// Holds a conversation with a token. Returns how it ended and the lines
/// that were answered.
fn converse_with_token(requests: &[&str]) -> (Result<(), String>, Vec<String>) {
    let requests = requests.join("\n");
    let mut answers = Vec::new();
    let ended = converse(
        FINGERPRINT,
        |_| session(Token::default()),
        requests.as_bytes(),
        &mut answers,
    );
    let answers = String::from_utf8(answers).unwrap();
    (ended, answers.lines().map(str::to_string).collect())
}

/// The answers to these actions on a fresh token, each asked for without
/// the slow observers.
fn perform(actions: &[&str]) -> Vec<String> {
    let mut requests = vec![START.to_string()];
    for action in actions {
        requests.push(format!(
            "{{\"perform\":{{\"action\":{action},\"thorough\":false}}}}"
        ));
    }
    let requests: Vec<&str> = requests.iter().map(String::as_str).collect();
    let (ended, mut answers) = converse_with_token(&requests);
    assert_eq!(ended, Ok(()));
    answers.remove(0);
    answers
}

/// How the conversation ends when this action is asked of a fresh token.
fn problem_with(action: &str) -> String {
    let request = format!("{{\"perform\":{{\"action\":{action},\"thorough\":false}}}}");
    let (ended, answers) = converse_with_token(&[START, &request]);
    assert_eq!(answers, ["\"started\""]);
    let problem = ended.unwrap_err();
    problem
        .strip_prefix(&format!("could not handle the request {request}: "))
        .unwrap_or_else(|| panic!("the request is not named in: {problem}"))
        .to_string()
}

fn json(text: &str) -> Json {
    Json::parse(text).unwrap()
}

#[test]
fn the_greeting_carries_the_fingerprint_in_the_file() {
    assert_eq!(FINGERPRINT, "token-1");
    let (ended, answers) =
        converse_with_token(&[r#"{"hello":{"protocol":2,"fingerprint":"token-1"}}"#]);
    assert_eq!(ended, Ok(()));
    assert_eq!(
        answers,
        [r#"{"hello":{"protocol":2,"fingerprint":"token-1"}}"#]
    );
}

#[test]
fn an_action_is_carried_out_and_reported() {
    let answers = perform(&[r#"{"rename":{"type":"pawn","nickName":null}}"#]);
    assert_eq!(
        answers,
        [concat!(
            r#"{"performed":{"returned":"done","#,
            r#""announced":[{"renamed":{"from":"","to":"pawn"}}],"#,
            r#""sightings":[{"observer":"the \"status\" line","#,
            r#""view":{"type":"pawn","nickName":null,"position":0,"isHome":true}}]}}"#
        )]
    );
}

#[test]
fn inputs_are_found_by_name_whatever_their_order() {
    let answers = perform(&[
        r#"{"move":{"path":["north","southEast"],"by":-3}}"#,
        r#"{"rename":{"nickName":"Þór \"the\" pawn","type":"pawn"}}"#,
    ]);
    assert_eq!(
        answers,
        [
            concat!(
                r#"{"performed":{"returned":{"movedTo":{"position":-3,"via":["north","southEast"]}},"#,
                r#""announced":[],"#,
                r#""sightings":[{"observer":"the \"status\" line","#,
                r#""view":{"type":"","nickName":null,"position":-3,"isHome":false}}]}}"#
            ),
            concat!(
                r#"{"performed":{"returned":"done","#,
                r#""announced":[{"renamed":{"from":"","to":"pawn"}}],"#,
                r#""sightings":[{"observer":"the \"status\" line","#,
                r#""view":{"type":"pawn","nickName":"Þór \"the\" pawn","position":-3,"isHome":false}}]}}"#
            ),
        ]
    );
}

#[test]
fn slow_observers_are_asked_only_at_thorough_steps() {
    let (ended, answers) = converse_with_token(&[
        START,
        r#"{"perform":{"action":{"move":{"by":2,"path":["north"]}},"thorough":true}}"#,
        r#"{"perform":{"action":{"move":{"by":0,"path":["southEast"]}},"thorough":false}}"#,
        r#"{"perform":{"action":{"move":{"by":0,"path":[]}},"thorough":false}}"#,
        r#""stop""#,
    ]);
    assert_eq!(ended, Ok(()));
    let status = r#"{"type":"","nickName":null,"position":2,"isHome":false}"#;
    assert_eq!(
        answers[1..],
        [
            format!(
                concat!(
                    r#"{{"performed":{{"returned":{{"movedTo":{{"position":2,"via":["north"]}}}},"#,
                    r#""announced":[],"sightings":["#,
                    r#"{{"observer":"the \"status\" line","view":{status}}},"#,
                    r#"{{"observer":"the full audit","#,
                    r#""view":{{"status":{status},"moves":1,"trail":[["north"]]}}}}]}}}}"#
                ),
                status = status
            ),
            format!(
                concat!(
                    r#"{{"performed":{{"returned":{{"refused":{{"match":"southEast"}}}},"#,
                    r#""announced":[],"sightings":["#,
                    r#"{{"observer":"the \"status\" line","view":{status}}}]}}}}"#
                ),
                status = status
            ),
            format!(
                concat!(
                    r#"{{"performed":{{"returned":{{"refused":{{"match":null}}}},"#,
                    r#""announced":[],"sightings":["#,
                    r#"{{"observer":"the \"status\" line","view":{status}}}]}}}}"#
                ),
                status = status
            ),
        ]
    );
}

#[test]
fn announcements_are_reported_once() {
    let answers = perform(&[r#""reset""#, r#"{"move":{"by":1,"path":[]}}"#]);
    assert!(
        answers[0].contains(r#""announced":["wasReset"]"#),
        "{}",
        answers[0]
    );
    assert!(answers[1].contains(r#""announced":[]"#), "{}", answers[1]);
}

#[test]
fn every_start_makes_a_fresh_token() {
    let moved = r#"{"perform":{"action":{"move":{"by":5,"path":[]}},"thorough":false}}"#;
    let (ended, answers) = converse_with_token(&[START, moved, moved, START, moved, r#""stop""#]);
    assert_eq!(ended, Ok(()));
    assert!(answers[1].contains(r#""position":5,"isHome""#));
    assert!(answers[2].contains(r#""position":10,"isHome""#));
    assert_eq!(answers[3], r#""started""#);
    assert!(answers[4].contains(r#""position":5,"isHome""#));
}

#[test]
fn an_action_the_rulebook_does_not_have_ends_the_conversation() {
    assert_eq!(
        problem_with(r#""fly""#),
        r#""fly" is not an action this driver knows"#
    );
    assert_eq!(
        problem_with(r#"{"fly":{"to":"the moon"}}"#),
        r#"{"fly":{"to":"the moon"}} is not an action this driver knows"#
    );
    assert_eq!(
        problem_with(r#"{"reset":{}}"#),
        r#"{"reset":{}} is not an action this driver knows"#
    );
    assert_eq!(
        problem_with(r#""move""#),
        r#""move" is not an action this driver knows"#
    );
    assert_eq!(problem_with("7"), "7 is not an action this driver knows");
}

#[test]
fn an_input_that_does_not_fit_ends_the_conversation() {
    assert_eq!(
        problem_with(r#"{"move":{"by":2147483648,"path":[]}}"#),
        "move.by: expected a whole number from -2147483648 to 2147483647, found 2147483648"
    );
    assert_eq!(
        problem_with(r#"{"move":{"by":1,"path":["north","up"]}}"#),
        r#"move.path: item 1: "up" is not a case of Direction"#
    );
    assert_eq!(
        problem_with(r#"{"rename":{"type":"pawn"}}"#),
        r#"rename.nickName is missing from {"type":"pawn"}"#
    );
    assert_eq!(
        problem_with(r#"{"rename":{"type":7,"nickName":null}}"#),
        "rename.type: expected a string, found 7"
    );
    assert_eq!(
        problem_with(r#"{"rename":["pawn",null]}"#),
        r#"expected the fields of rename in an object, found ["pawn",null]"#
    );
}

#[test]
fn every_type_travels_as_the_vocabulary_says_and_reads_back() {
    fn there_and_back<T: ToJson + FromJson + PartialEq + std::fmt::Debug>(value: T, wire: &str) {
        assert_eq!(value.to_json().to_string(), wire);
        assert_eq!(T::from_json(&json(wire)), Ok(value));
    }

    there_and_back(Direction::SouthEast, r#""southEast""#);
    there_and_back(Outcome::Done, r#""done""#);
    there_and_back(
        Outcome::MovedTo {
            position: -4,
            via: vec![Direction::North],
        },
        r#"{"movedTo":{"position":-4,"via":["north"]}}"#,
    );
    there_and_back(
        Outcome::Refused { r#match: None },
        r#"{"refused":{"match":null}}"#,
    );
    there_and_back(
        Event::Renamed {
            from: "a".to_string(),
            to: "b".to_string(),
        },
        r#"{"renamed":{"from":"a","to":"b"}}"#,
    );
    there_and_back(Event::WasReset, r#""wasReset""#);
    there_and_back(
        Audit {
            status: Status {
                r#type: "pawn".to_string(),
                nick_name: Some("Þór".to_string()),
                position: 7,
                is_home: false,
            },
            moves: 2,
            trail: vec![vec![], vec![Direction::North, Direction::SouthEast]],
        },
        concat!(
            r#"{"status":{"type":"pawn","nickName":"Þór","position":7,"isHome":false},"#,
            r#""moves":2,"trail":[[],["north","southEast"]]}"#
        ),
    );
}

#[test]
fn a_value_that_is_not_of_the_type_is_refused_with_its_place() {
    assert_eq!(
        Outcome::from_json(&json(r#""movedTo""#)),
        Err(r#""movedTo" is not a case of Outcome"#.to_string())
    );
    assert_eq!(
        Outcome::from_json(&json(r#"{"done":{}}"#)),
        Err(r#"{"done":{}} is not a case of Outcome"#.to_string())
    );
    assert_eq!(
        Outcome::from_json(&json(r#"{"refused":{"match":"up"}}"#)),
        Err(r#"Outcome.refused.match: "up" is not a case of Direction"#.to_string())
    );
    assert_eq!(
        Audit::from_json(&json(
            r#"{"moves":1,"trail":[],"status":{"type":"","nickName":null,"position":"x","isHome":true}}"#
        )),
        Err(
            r#"Audit.status: Status.position: expected a whole number from -2147483648 to 2147483647, found "x""#
                .to_string()
        )
    );
    assert_eq!(
        Status::from_json(&json("[]")),
        Err("expected the fields of Status in an object, found []".to_string())
    );
}

#[test]
fn a_type_is_copy_when_all_of_it_is() {
    fn is_copy<T: Copy>() {}
    is_copy::<Direction>();
}
