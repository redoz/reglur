//! The code `rulebook!` generates for the smallest vocabulary there could
//! be, with and without a driver that listens to the limit of each step, and
//! for one whose names are all taken by something else in Rust or in the
//! generated code.

use std::cell::RefCell;
use std::rc::Rc;
use std::time::Duration;

use reglur_driver::wire::{FromJson, ToJson};
use reglur_driver::{converse, Run};

/// The request that starts a run.
const START: &str = r#"{"start":{"scenario":"a scenario","run":"k7f3q2-014"}}"#;

mod counter {
    reglur_driver::rulebook!("tests/vocabularies/counter.rulebook.json");

    #[derive(Default)]
    pub struct Counter(u32);

    impl Driver for Counter {
        fn tick(&mut self) -> u32 {
            self.0 += 1;
            self.0
        }

        fn face(&mut self) -> Face {
            Face { count: self.0 }
        }
    }
}

mod timed {
    use std::cell::RefCell;
    use std::rc::Rc;
    use std::time::Duration;

    reglur_driver::rulebook!("tests/vocabularies/counter.rulebook.json");

    /// What a `Timed` counter was asked to do, in the order it was asked.
    #[derive(Debug, Clone, PartialEq, Eq)]
    pub enum Asked {
        Limit(Option<Duration>),
        Tick,
        Face,
    }

    /// A counter that writes down everything it is asked, and that gives up
    /// when the step's limit is no time at all.
    pub struct Timed {
        pub asked: Rc<RefCell<Vec<Asked>>>,
        pub limit: Option<Duration>,
        pub count: u32,
    }

    impl Driver for Timed {
        fn tick(&mut self) -> u32 {
            self.asked.borrow_mut().push(Asked::Tick);
            if self.limit == Some(Duration::ZERO) {
                panic!("the counter did not tick within {:?}", Duration::ZERO);
            }
            self.count += 1;
            self.count
        }

        fn face(&mut self) -> Face {
            self.asked.borrow_mut().push(Asked::Face);
            Face { count: self.count }
        }

        fn limit(&mut self, limit: Option<Duration>) {
            self.asked.borrow_mut().push(Asked::Limit(limit));
            self.limit = limit;
        }
    }
}

mod awkward {
    reglur_driver::rulebook!("tests/vocabularies/awkward.rulebook.json");

    pub struct Awkward;

    impl Driver for Awkward {
        fn serve(&mut self, self_: Option, json: String) -> ::std::vec::Vec<Result> {
            let mut results = vec![Result::Err { fields: json }];
            if self_.inputs.is_some() {
                results.push(Result::Ok);
            }
            results
        }

        fn session(&mut self, thorough: bool, action: Vec) -> ::std::vec::Vec<Result> {
            match action {
                Vec::Self_ => vec![],
                Vec::Json { json, f0 } => vec![Result::Err {
                    fields: String {
                        fields: format!("{thorough} {json} {f0}"),
                    },
                }],
            }
        }

        fn running(&mut self) -> Nothing {
            Nothing {}
        }
    }
}

fn answers_to(requests: &[&str], answer: impl FnOnce(&[u8], &mut Vec<u8>)) -> Vec<String> {
    let requests = requests.join("\n");
    let mut answers = Vec::new();
    answer(requests.as_bytes(), &mut answers);
    let answers = String::from_utf8(answers).unwrap();
    answers.lines().map(str::to_string).collect()
}

#[test]
fn the_smallest_vocabulary() {
    let tick = r#"{"perform":{"action":"tick","thorough":true}}"#;
    let answers = answers_to(&[START, tick, tick, r#""stop""#], |requests, answers| {
        let start = |_: &Run| counter::session(counter::Counter::default());
        assert_eq!(
            converse(counter::FINGERPRINT, start, requests, answers),
            Ok(())
        );
    });
    assert_eq!(
        answers,
        [
            r#""started""#,
            r#"{"performed":{"returned":1,"announced":[],"sightings":[{"observer":"the face","view":{"count":1}}]}}"#,
            r#"{"performed":{"returned":2,"announced":[],"sightings":[{"observer":"the face","view":{"count":2}}]}}"#,
        ]
    );
}

#[test]
fn a_driver_that_leaves_the_limit_out_works_with_one_and_without() {
    let answers = answers_to(
        &[
            START,
            r#"{"perform":{"action":"tick","thorough":true,"within":5000}}"#,
            r#"{"perform":{"action":"tick","thorough":true}}"#,
            r#"{"perform":{"action":"tick","thorough":false,"within":0}}"#,
            r#""stop""#,
        ],
        |requests, answers| {
            let start = |_: &Run| counter::session(counter::Counter::default());
            assert_eq!(
                converse(counter::FINGERPRINT, start, requests, answers),
                Ok(())
            );
        },
    );
    assert_eq!(
        answers,
        [
            r#""started""#,
            r#"{"performed":{"returned":1,"announced":[],"sightings":[{"observer":"the face","view":{"count":1}}]}}"#,
            r#"{"performed":{"returned":2,"announced":[],"sightings":[{"observer":"the face","view":{"count":2}}]}}"#,
            r#"{"performed":{"returned":3,"announced":[],"sightings":[{"observer":"the face","view":{"count":3}}]}}"#,
        ]
    );
}

/// Holds a conversation with a `Timed` counter. Returns how it ended, the
/// lines that were answered, and what the counter was asked.
fn converse_with_timed(
    requests: &[&str],
) -> (
    std::result::Result<(), String>,
    Vec<String>,
    Vec<timed::Asked>,
) {
    let asked = Rc::new(RefCell::new(Vec::new()));
    let mut ended = Ok(());
    let answers = answers_to(requests, |requests, answers| {
        let start = |_: &Run| {
            timed::session(timed::Timed {
                asked: Rc::clone(&asked),
                limit: None,
                count: 0,
            })
        };
        ended = converse(timed::FINGERPRINT, start, requests, answers);
    });
    let asked = asked.borrow().clone();
    (ended, answers, asked)
}

#[test]
fn the_driver_is_told_the_limit_of_each_step_before_its_action() {
    use timed::Asked::{Face, Limit, Tick};

    let (ended, answers, asked) = converse_with_timed(&[
        START,
        r#"{"perform":{"action":"tick","thorough":true,"within":5000}}"#,
        r#"{"perform":{"action":"tick","thorough":false}}"#,
        r#"{"perform":{"within":250,"thorough":false,"action":"tick"}}"#,
        r#""stop""#,
    ]);
    assert_eq!(ended, Ok(()));
    assert_eq!(answers.len(), 4);
    assert_eq!(
        asked,
        [
            Limit(Some(Duration::from_millis(5000))),
            Tick,
            Face,
            // A step without a limit takes away the one before it.
            Limit(None),
            Tick,
            Face,
            Limit(Some(Duration::from_millis(250))),
            Tick,
            Face,
        ]
    );
}

#[test]
fn a_driver_that_gives_up_at_the_limit_ends_the_conversation_with_its_message() {
    use timed::Asked::{Limit, Tick};

    let request = r#"{"perform":{"action":"tick","thorough":true,"within":0}}"#;
    let (ended, answers, asked) = converse_with_timed(&[START, request, START]);
    assert_eq!(
        ended,
        Err(format!(
            "could not handle the request {request}: \
             the driver panicked: the counter did not tick within 0ns"
        ))
    );
    assert_eq!(answers, [r#""started""#]);
    assert_eq!(asked, [Limit(Some(Duration::ZERO)), Tick]);
}

#[test]
fn a_limit_that_is_not_a_time_is_refused_before_the_driver_is_asked_anything() {
    let request = r#"{"perform":{"action":"tick","thorough":true,"within":"soon"}}"#;
    let (ended, answers, asked) = converse_with_timed(&[START, request]);
    assert_eq!(
        ended,
        Err(format!(
            "could not handle the request {request}: perform.within: \
             expected a whole number of milliseconds, 0 or more, found \"soon\""
        ))
    );
    assert_eq!(answers, [r#""started""#]);
    assert!(asked.is_empty());
}

#[test]
fn names_that_are_taken_do_not_get_in_the_way() {
    let answers = answers_to(
        &[
            START,
            r#"{"perform":{"action":{"serve":{"self":{"inputs":3},"json":{"fields":"x"}}},"thorough":false}}"#,
            r#"{"perform":{"action":{"session":{"thorough":true,"action":{"json":{"json":-1,"f0":2}}}},"thorough":true}}"#,
            r#"{"perform":{"action":{"session":{"thorough":false,"action":"self"}},"thorough":false}}"#,
        ],
        |requests, answers| {
            let start = |_: &Run| awkward::session(awkward::Awkward);
            assert_eq!(
                converse(awkward::FINGERPRINT, start, requests, answers),
                Ok(())
            );
        },
    );
    assert_eq!(
        answers,
        [
            r#""started""#,
            r#"{"performed":{"returned":[{"Err":{"fields":{"fields":"x"}}},"Ok"],"announced":[],"sightings":[]}}"#,
            concat!(
                r#"{"performed":{"returned":[{"Err":{"fields":{"fields":"true -1 2"}}}],"announced":[],"#,
                r#""sightings":[{"observer":"the only observer","view":{}}]}}"#
            ),
            r#"{"performed":{"returned":[],"announced":[],"sightings":[]}}"#,
        ]
    );
}

#[test]
fn a_type_may_hold_itself_in_a_list() {
    let nested = awkward::D::Session {
        inside: vec![awkward::D::Session { inside: vec![] }],
    };
    let wire = r#"{"session":{"inside":[{"session":{"inside":[]}}]}}"#;
    assert_eq!(nested.to_json().to_string(), wire);
    assert_eq!(
        awkward::D::from_json(&reglur_driver::Json::parse(wire).unwrap()),
        Ok(nested)
    );
}

#[test]
fn a_choice_with_no_cases_has_no_values() {
    let read = |text| awkward::Json::from_json(&reglur_driver::Json::parse(text).unwrap());
    assert_eq!(read(r#"{"never":null}"#), Ok(awkward::Json { never: None }));
    assert_eq!(
        read(r#"{"never":"ever"}"#),
        Err(r#"Json.never: "ever" is not a case of Never"#.to_string())
    );
    assert_eq!(read("{}"), Err("Json.never is missing from {}".to_string()));
}
