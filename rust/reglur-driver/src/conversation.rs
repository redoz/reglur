//! The driver's side of the conversation with the runner: one line of JSON
//! in for each request, one line out for each answer.

use std::io::{self, BufRead, Write};
use std::panic::{self, AssertUnwindSafe};
use std::process::ExitCode;

use crate::{wire, Json};

/// The version of the conversation that this crate holds.
const PROTOCOL: i64 = 1;

/// A running system under test (SUT), as the conversation sees it.
///
/// The `session` function that `rulebook!` generates makes one of these out
/// of an implementation of the generated `Driver` trait.
pub trait Session {
    /// Carries out one action on the SUT and reports what happened.
    ///
    /// `action` is as the runner sent it: `"cancel"`, or
    /// `{"insert": {"coin": "dime"}}`. `thorough` says whether to ask the
    /// slow observers too. An error ends the conversation.
    fn perform(&mut self, action: &Json, thorough: bool) -> Result<Performed, String>;
}

/// What happened when an action was carried out.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Performed {
    /// What the action handed back.
    pub returned: Json,
    /// Everything announced since the previous action, oldest first.
    pub announced: Vec<Json>,
    /// What the observers see now, in any order.
    pub sightings: Vec<Sighting>,
}

/// What one observer sees.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Sighting {
    /// The observer's `shownAs` in the vocabulary file.
    pub observer: String,
    /// Everything it sees.
    pub view: Json,
}

/// Holds the conversation with the runner on standard input and output,
/// until the runner says stop.
///
/// `fingerprint` is the one in the vocabulary file the driver was built
/// from. `start` makes a fresh SUT; it is called at the start of
/// every scenario.
///
/// Return what this returns from `main`. If the conversation could not go
/// on, the reason has been written to standard error and the exit code says
/// that the driver failed.
pub fn serve<S: Session>(fingerprint: &str, start: impl FnMut() -> S) -> ExitCode {
    match converse(fingerprint, start, io::stdin().lock(), io::stdout()) {
        Ok(()) => ExitCode::SUCCESS,
        Err(problem) => {
            eprintln!("reglur driver: {problem}");
            ExitCode::FAILURE
        }
    }
}

/// Holds the conversation: reads requests from `requests`, one on each line,
/// and writes the answer to each on a line of `answers`. [`serve`] is this on
/// standard input and output.
///
/// Returns when the runner says stop or `requests` ends. The error, if the
/// conversation could not go on, says which request it was handling and what
/// went wrong: a request that cannot be understood, an action that cannot be
/// read, or a panic in the SUT or the driver.
pub fn converse<S: Session>(
    fingerprint: &str,
    mut start: impl FnMut() -> S,
    requests: impl BufRead,
    mut answers: impl Write,
) -> Result<(), String> {
    let mut session = None;
    for line in requests.lines() {
        let line = line.map_err(|problem| format!("could not read a request: {problem}"))?;
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        let answer = answer_to(line, fingerprint, &mut start, &mut session)
            .map_err(|problem| format!("could not handle the request {line}: {problem}"))?;
        let Some(answer) = answer else {
            return Ok(());
        };
        // The runner waits for each answer before it sends the next request.
        writeln!(answers, "{answer}")
            .and_then(|()| answers.flush())
            .map_err(|problem| format!("could not answer the request {line}: {problem}"))?;
    }
    Ok(())
}

/// The answer to one request. `None` when the request is to stop.
fn answer_to<S: Session>(
    line: &str,
    fingerprint: &str,
    start: &mut impl FnMut() -> S,
    session: &mut Option<S>,
) -> Result<Option<Json>, String> {
    let request = Json::parse(line).map_err(|problem| format!("it is not JSON: {problem}"))?;
    let answer = match wire::case_parts(&request) {
        Some(("hello", Some(_))) => wire::case(
            "hello",
            [
                ("protocol", Json::Number(PROTOCOL)),
                ("fingerprint", Json::String(fingerprint.to_string())),
            ],
        ),
        Some(("start", None)) => {
            // The old SUT goes before the new one is made, in case
            // there can only be one at a time.
            *session = None;
            *session = Some(guarded(start)?);
            Json::String("started".to_string())
        }
        Some(("perform", Some(perform))) => {
            let action = perform
                .get("action")
                .ok_or_else(|| format!("perform.action is missing from {perform}"))?;
            let thorough = wire::field(perform, "perform", "thorough")?;
            let session = session
                .as_mut()
                .ok_or("no system under test is running, because no \"start\" came first")?;
            let performed = guarded(|| session.perform(action, thorough))??;
            let sightings = performed.sightings.into_iter().map(|sighting| {
                Json::object([
                    ("observer", Json::String(sighting.observer)),
                    ("view", sighting.view),
                ])
            });
            wire::case(
                "performed",
                [
                    ("returned", performed.returned),
                    ("announced", Json::Array(performed.announced)),
                    ("sightings", Json::Array(sightings.collect())),
                ],
            )
        }
        Some(("stop", None)) => return Ok(None),
        _ => return Err("it is not a request this driver understands".to_string()),
    };
    Ok(Some(answer))
}

/// Runs code that belongs to the driver or the SUT, and turns a
/// panic in it into an error. The panic has already written its own message
/// to standard error by then.
fn guarded<T>(work: impl FnOnce() -> T) -> Result<T, String> {
    panic::catch_unwind(AssertUnwindSafe(work)).map_err(|panic| {
        let message = panic
            .downcast_ref::<&str>()
            .map(|message| message.to_string())
            .or_else(|| panic.downcast_ref::<String>().cloned())
            .unwrap_or_else(|| "it gave no message".to_string());
        format!("the driver panicked: {message}")
    })
}

#[cfg(test)]
mod tests {
    use std::cell::Cell;
    use std::rc::Rc;

    use super::*;

    /// Hands back the action it was given, announces 1 and 2, and has a
    /// quick observer and a slow one. The actions `"fail"` and `"panic"` do
    /// that.
    struct Echo;

    impl Session for Echo {
        fn perform(&mut self, action: &Json, thorough: bool) -> Result<Performed, String> {
            if *action == Json::String("fail".to_string()) {
                return Err("the echo has no such action".to_string());
            }
            if *action == Json::String("panic".to_string()) {
                panic!("the echo fell over");
            }
            let mut sightings = vec![wire::sighting("the quick one", &true)];
            if thorough {
                sightings.push(wire::sighting("the slow one", &vec![1u32, 2]));
            }
            Ok(Performed {
                returned: action.clone(),
                announced: vec![Json::Number(1), Json::Number(2)],
                sightings,
            })
        }
    }

    /// Holds a conversation with an `Echo`. Returns how it ended and the
    /// lines that were answered.
    fn converse_with_echo(requests: &[&str]) -> (Result<(), String>, Vec<String>) {
        let requests = requests.join("\n");
        let mut answers = Vec::new();
        let ended = converse("abc", || Echo, requests.as_bytes(), &mut answers);
        let answers = String::from_utf8(answers).unwrap();
        (ended, answers.lines().map(str::to_string).collect())
    }

    #[test]
    fn a_whole_conversation() {
        let (ended, answers) = converse_with_echo(&[
            r#"{"hello":{"protocol":1,"fingerprint":"abc"}}"#,
            r#""start""#,
            r#"{"perform":{"action":{"insert":{"coin":"dime"}},"thorough":false}}"#,
            r#"{"perform":{"action":"cancel","thorough":true}}"#,
            r#""stop""#,
        ]);
        assert_eq!(ended, Ok(()));
        assert_eq!(
            answers,
            [
                r#"{"hello":{"protocol":1,"fingerprint":"abc"}}"#,
                r#""started""#,
                concat!(
                    r#"{"performed":{"returned":{"insert":{"coin":"dime"}},"announced":[1,2],"#,
                    r#""sightings":[{"observer":"the quick one","view":true}]}}"#
                ),
                concat!(
                    r#"{"performed":{"returned":"cancel","announced":[1,2],"#,
                    r#""sightings":[{"observer":"the quick one","view":true},"#,
                    r#"{"observer":"the slow one","view":[1,2]}]}}"#
                ),
            ]
        );
    }

    #[test]
    fn the_greeting_carries_the_drivers_own_fingerprint() {
        let mut answers = Vec::new();
        let ended = converse(
            "the \"driver's\"",
            || Echo,
            r#"{"hello":{"protocol":1,"fingerprint":"the runner's"}}"#.as_bytes(),
            &mut answers,
        );
        assert_eq!(ended, Ok(()));
        assert_eq!(
            String::from_utf8(answers).unwrap(),
            "{\"hello\":{\"protocol\":1,\"fingerprint\":\"the \\\"driver's\\\"\"}}\n"
        );

        let (ended, answers) = converse_with_echo(&[r#"{"hello":{"fingerprint":null}}"#]);
        assert_eq!(ended, Ok(()));
        assert_eq!(answers, [r#"{"hello":{"protocol":1,"fingerprint":"abc"}}"#]);
    }

    #[test]
    fn nothing_is_read_after_stop() {
        let (ended, answers) = converse_with_echo(&[r#""start""#, r#""stop""#, "not a request"]);
        assert_eq!(ended, Ok(()));
        assert_eq!(answers, [r#""started""#]);
    }

    #[test]
    fn the_end_of_the_requests_ends_the_conversation() {
        let (ended, answers) = converse_with_echo(&[r#""start""#]);
        assert_eq!(ended, Ok(()));
        assert_eq!(answers, [r#""started""#]);

        assert_eq!(converse_with_echo(&[]), (Ok(()), vec![]));
    }

    #[test]
    fn a_request_may_be_spaced_and_ordered_in_any_way() {
        let (ended, answers) = converse_with_echo(&[
            "",
            "  \"start\"  \r",
            "   ",
            "{ \"perform\" : { \"thorough\" : false , \"action\" : \"cancel\" } }\r",
        ]);
        assert_eq!(ended, Ok(()));
        assert_eq!(answers.len(), 2);
        assert_eq!(answers[0], r#""started""#);
        assert!(answers[1].starts_with(r#"{"performed":{"returned":"cancel","#));
    }

    #[test]
    fn every_start_makes_a_fresh_system_after_dropping_the_old_one() {
        struct Counted {
            running: Rc<Cell<u32>>,
            performed: u32,
        }

        impl Session for Counted {
            fn perform(&mut self, _: &Json, _: bool) -> Result<Performed, String> {
                self.performed += 1;
                Ok(Performed {
                    returned: Json::Number(i64::from(self.performed)),
                    announced: vec![],
                    sightings: vec![],
                })
            }
        }

        impl Drop for Counted {
            fn drop(&mut self) {
                self.running.set(self.running.get() - 1);
            }
        }

        let running = Rc::new(Cell::new(0));
        let most_running = Cell::new(0);
        let start = || {
            running.set(running.get() + 1);
            most_running.set(most_running.get().max(running.get()));
            Counted {
                running: Rc::clone(&running),
                performed: 0,
            }
        };
        let perform = r#"{"perform":{"action":"count","thorough":false}}"#;
        let requests = [
            r#""start""#,
            perform,
            perform,
            r#""start""#,
            perform,
            r#""stop""#,
        ]
        .join("\n");
        let mut answers = Vec::new();

        let ended = converse("abc", start, requests.as_bytes(), &mut answers);

        assert_eq!(ended, Ok(()));
        let returned = |count: u32| {
            format!("{{\"performed\":{{\"returned\":{count},\"announced\":[],\"sightings\":[]}}}}")
        };
        assert_eq!(
            String::from_utf8(answers)
                .unwrap()
                .lines()
                .collect::<Vec<_>>(),
            [
                "\"started\"",
                &returned(1),
                &returned(2),
                "\"started\"",
                &returned(1)
            ]
        );
        assert_eq!(most_running.get(), 1);
        assert_eq!(running.get(), 0);
    }

    #[test]
    fn every_answer_is_flushed_as_soon_as_it_is_written() {
        #[derive(Default)]
        struct Pipe {
            waiting: Vec<u8>,
            sent: Vec<String>,
        }

        impl Write for Pipe {
            fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
                self.waiting.extend_from_slice(bytes);
                Ok(bytes.len())
            }

            fn flush(&mut self) -> io::Result<()> {
                let waiting = std::mem::take(&mut self.waiting);
                self.sent.push(String::from_utf8(waiting).unwrap());
                Ok(())
            }
        }

        let requests = [
            r#"{"hello":{"protocol":1,"fingerprint":null}}"#,
            r#""start""#,
            r#""stop""#,
        ]
        .join("\n");
        let mut pipe = Pipe::default();

        let ended = converse("abc", || Echo, requests.as_bytes(), &mut pipe);

        assert_eq!(ended, Ok(()));
        assert_eq!(
            pipe.sent,
            [
                "{\"hello\":{\"protocol\":1,\"fingerprint\":\"abc\"}}\n",
                "\"started\"\n"
            ]
        );
        assert!(pipe.waiting.is_empty());
    }

    #[test]
    fn a_request_that_cannot_be_understood_ends_the_conversation() {
        for (request, problem) in [
            (
                "{\"perform\":",
                "it is not JSON: the text ends where a value should be at line 1, column 12",
            ),
            ("\"restart\"", "it is not a request this driver understands"),
            (
                "{\"start\":{}}",
                "it is not a request this driver understands",
            ),
            ("\"hello\"", "it is not a request this driver understands"),
            ("42", "it is not a request this driver understands"),
            (
                "{\"perform\":{\"thorough\":true}}",
                "perform.action is missing from {\"thorough\":true}",
            ),
            (
                "{\"perform\":{\"action\":\"cancel\"}}",
                "perform.thorough is missing from {\"action\":\"cancel\"}",
            ),
            (
                "{\"perform\":{\"action\":\"cancel\",\"thorough\":1}}",
                "perform.thorough: expected true or false, found 1",
            ),
        ] {
            let (ended, answers) = converse_with_echo(&["\"start\"", request, "\"start\""]);
            assert_eq!(
                ended,
                Err(format!("could not handle the request {request}: {problem}"))
            );
            assert_eq!(answers, ["\"started\""], "{request}");
        }
    }

    #[test]
    fn an_action_before_any_start_ends_the_conversation() {
        let request = r#"{"perform":{"action":"cancel","thorough":false}}"#;
        let (ended, answers) = converse_with_echo(&[request]);
        assert_eq!(
            ended,
            Err(format!(
                "could not handle the request {request}: \
                 no system under test is running, because no \"start\" came first"
            ))
        );
        assert!(answers.is_empty());
    }

    #[test]
    fn an_action_the_session_refuses_ends_the_conversation() {
        let request = r#"{"perform":{"action":"fail","thorough":false}}"#;
        let (ended, answers) = converse_with_echo(&["\"start\"", request]);
        assert_eq!(
            ended,
            Err(format!(
                "could not handle the request {request}: the echo has no such action"
            ))
        );
        assert_eq!(answers, ["\"started\""]);
    }

    #[test]
    fn a_panic_ends_the_conversation_and_names_the_request() {
        let request = r#"{"perform":{"action":"panic","thorough":false}}"#;
        let (ended, answers) = converse_with_echo(&["\"start\"", request]);
        assert_eq!(
            ended,
            Err(format!(
                "could not handle the request {request}: the driver panicked: the echo fell over"
            ))
        );
        assert_eq!(answers, ["\"started\""]);

        let mut answers = Vec::new();
        let start = || -> Echo { panic!("no application today: {}", 404) };
        let ended = converse("abc", start, "\"start\"".as_bytes(), &mut answers);
        assert_eq!(
            ended,
            Err("could not handle the request \"start\": \
                 the driver panicked: no application today: 404"
                .to_string())
        );
        assert!(answers.is_empty());
    }

    #[test]
    fn requests_that_are_not_text_end_the_conversation() {
        let mut answers = Vec::new();
        let ended = converse("abc", || Echo, &[0xff, 0xfe, b'\n'][..], &mut answers);
        assert!(ended.unwrap_err().starts_with("could not read a request: "));
    }

    #[test]
    fn an_answer_that_cannot_be_written_ends_the_conversation() {
        struct Closed;

        impl Write for Closed {
            fn write(&mut self, _: &[u8]) -> io::Result<usize> {
                Err(io::Error::new(
                    io::ErrorKind::BrokenPipe,
                    "the pipe is closed",
                ))
            }

            fn flush(&mut self) -> io::Result<()> {
                Ok(())
            }
        }

        let ended = converse("abc", || Echo, "\"start\"".as_bytes(), Closed);
        assert_eq!(
            ended,
            Err("could not answer the request \"start\": the pipe is closed".to_string())
        );
    }
}
