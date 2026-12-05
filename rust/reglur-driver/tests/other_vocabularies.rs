//! The code `rulebook!` generates for the smallest vocabulary there could
//! be, and for one whose names are all taken by something else in Rust or in
//! the generated code.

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
