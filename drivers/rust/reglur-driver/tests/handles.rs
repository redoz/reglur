//! The code `rulebook!` generates for a vocabulary with handles, which are
//! names that the system under test chooses, held to a conversation in
//! which every start says which run it starts.

use reglur_driver::wire::{FromJson, ToJson};
use reglur_driver::{converse, Json, Run};

reglur_driver::rulebook!("tests/vocabularies/bookings.rulebook.json");

/// A calendar that numbers its own bookings. It is named after the run
/// that made it, as one on a shared system under test would be.
struct Bookings {
    calendar: String,
    next: u32,
    booked: Vec<Booking>,
    cancelled: Vec<String>,
}

impl Bookings {
    fn new(run: &Run) -> Bookings {
        Bookings {
            calendar: run.name("front desk"),
            next: 100,
            booked: Vec::new(),
            cancelled: Vec::new(),
        }
    }

    /// Whether there was such a booking to take away.
    fn remove(&mut self, number: &str) -> bool {
        let before = self.booked.len();
        self.booked.retain(|booking| booking.number != number);
        self.booked.len() < before
    }
}

impl Driver for Bookings {
    fn book(&mut self, customer: String) -> Returned {
        self.next += 1;
        let number = format!("B-{}", self.next);
        self.booked.push(Booking {
            number: number.clone(),
            customer,
        });
        Returned::Booked { number }
    }

    fn cancel(&mut self, number: String) -> Returned {
        if !self.remove(&number) {
            return Returned::UnknownBooking;
        }
        self.cancelled.push(number);
        Returned::Cancelled { how_many: 1 }
    }

    fn cancel_all(&mut self, numbers: Vec<String>, on_behalf_of: Option<String>) -> Returned {
        let mut how_many = 0;
        for number in numbers {
            let theirs = self.booked.iter().any(|booking| {
                booking.number == number
                    && on_behalf_of
                        .as_ref()
                        .is_none_or(|customer| *customer == booking.customer)
            });
            if theirs && self.remove(&number) {
                self.cancelled.push(number);
                how_many += 1;
            }
        }
        Returned::Cancelled { how_many }
    }

    fn calendar(&mut self) -> Calendar {
        Calendar {
            calendar: self.calendar.clone(),
            bookings: self
                .booked
                .iter()
                .map(|booking| booking.number.clone())
                .collect(),
            latest: self.booked.last().cloned(),
        }
    }

    fn announced(&mut self) -> Vec<String> {
        std::mem::take(&mut self.cancelled)
    }
}

/// Holds a conversation with a calendar. Returns how it ended and the lines
/// that were answered.
fn converse_with_bookings(requests: &[&str]) -> (Result<(), String>, Vec<String>) {
    let requests = requests.join("\n");
    let mut answers = Vec::new();
    let ended = converse(
        FINGERPRINT,
        |run| session(Bookings::new(run)),
        requests.as_bytes(),
        &mut answers,
    );
    let answers = String::from_utf8(answers).unwrap();
    (ended, answers.lines().map(str::to_string).collect())
}

fn start(run: &str) -> String {
    format!("{{\"start\":{{\"scenario\":\"someone else gets there first\",\"run\":\"{run}\"}}}}")
}

fn perform(action: &str) -> String {
    format!("{{\"perform\":{{\"action\":{action},\"thorough\":false}}}}")
}

fn json(text: &str) -> Json {
    Json::parse(text).unwrap()
}

#[test]
fn the_greeting_says_protocol_2() {
    let (ended, answers) =
        converse_with_bookings(&[r#"{"hello":{"protocol":2,"fingerprint":"bookings-1"}}"#]);
    assert_eq!(ended, Ok(()));
    assert_eq!(
        answers,
        [r#"{"hello":{"protocol":2,"fingerprint":"bookings-1"}}"#]
    );
}

#[test]
fn a_handle_travels_as_a_string_in_every_place() {
    let (ended, answers) = converse_with_bookings(&[
        &start("k7f3q2-014"),
        &perform(r#"{"book":{"customer":"Jane"}}"#),
        &perform(r#"{"book":{"customer":"Omar"}}"#),
        &perform(r#"{"cancel":{"number":"B-101"}}"#),
        &perform(r#"{"cancelAll":{"numbers":["B-102","B-101"],"onBehalfOf":"Omar"}}"#),
        r#""stop""#,
    ]);
    assert_eq!(ended, Ok(()));
    assert_eq!(
        answers,
        [
            r#""started""#,
            concat!(
                r#"{"performed":{"returned":{"booked":{"number":"B-101"}},"announced":[],"#,
                r#""sightings":[{"observer":"the calendar","view":{"calendar":"front desk-k7f3q2-014","#,
                r#""bookings":["B-101"],"latest":{"number":"B-101","customer":"Jane"}}}]}}"#
            ),
            concat!(
                r#"{"performed":{"returned":{"booked":{"number":"B-102"}},"announced":[],"#,
                r#""sightings":[{"observer":"the calendar","view":{"calendar":"front desk-k7f3q2-014","#,
                r#""bookings":["B-101","B-102"],"latest":{"number":"B-102","customer":"Omar"}}}]}}"#
            ),
            concat!(
                r#"{"performed":{"returned":{"cancelled":{"howMany":1}},"announced":["B-101"],"#,
                r#""sightings":[{"observer":"the calendar","view":{"calendar":"front desk-k7f3q2-014","#,
                r#""bookings":["B-102"],"latest":{"number":"B-102","customer":"Omar"}}}]}}"#
            ),
            concat!(
                r#"{"performed":{"returned":{"cancelled":{"howMany":1}},"announced":["B-102"],"#,
                r#""sightings":[{"observer":"the calendar","view":{"calendar":"front desk-k7f3q2-014","#,
                r#""bookings":[],"latest":null}}]}}"#
            ),
        ]
    );
}

#[test]
fn a_handle_that_was_never_given_out_is_a_name_like_any_other() {
    let (ended, answers) = converse_with_bookings(&[
        &start("k7f3q2-014"),
        &perform(r#"{"book":{"customer":"Jane"}}"#),
        &perform(r#"{"cancel":{"number":"?booking-7"}}"#),
        &perform(r#"{"cancelAll":{"numbers":["?booking-7","?booking-8"],"onBehalfOf":null}}"#),
    ]);
    assert_eq!(ended, Ok(()));
    assert!(
        answers[2].starts_with(r#"{"performed":{"returned":"unknownBooking","announced":[],"#),
        "{}",
        answers[2]
    );
    assert!(
        answers[3].starts_with(r#"{"performed":{"returned":{"cancelled":{"howMany":0}},"#),
        "{}",
        answers[3]
    );
    assert!(
        answers[3].contains(r#""bookings":["B-101"]"#),
        "{}",
        answers[3]
    );
}

#[test]
fn every_start_gives_the_driver_the_run_it_starts() {
    let book = perform(r#"{"book":{"customer":"Jane"}}"#);
    let (ended, answers) = converse_with_bookings(&[
        &start("k7f3q2-014"),
        &book,
        &start("k7f3q2-015"),
        &book,
        r#""stop""#,
    ]);
    assert_eq!(ended, Ok(()));
    assert!(
        answers[1].contains(r#""calendar":"front desk-k7f3q2-014""#),
        "{}",
        answers[1]
    );
    assert!(
        answers[3].contains(r#""calendar":"front desk-k7f3q2-015""#),
        "{}",
        answers[3]
    );
}

#[test]
fn the_id_and_the_scenario_reach_the_start() {
    let mut started = Vec::new();
    let mut answers = Vec::new();
    let ended = converse(
        FINGERPRINT,
        |run| {
            started.push((run.id().to_string(), run.scenario().to_string()));
            session(Bookings::new(run))
        },
        start("k7f3q2-014").as_bytes(),
        &mut answers,
    );
    assert_eq!(ended, Ok(()));
    assert_eq!(
        started,
        [(
            "k7f3q2-014".to_string(),
            "someone else gets there first".to_string()
        )]
    );
}

#[test]
fn a_bare_start_is_refused() {
    let (ended, answers) = converse_with_bookings(&[r#""start""#]);
    assert_eq!(
        ended,
        Err(
            "could not handle the request \"start\": it is not a request this driver understands"
                .to_string()
        )
    );
    assert!(answers.is_empty());
}

#[test]
fn a_handle_that_is_not_text_ends_the_conversation() {
    let request = perform(r#"{"cancel":{"number":101}}"#);
    let (ended, answers) = converse_with_bookings(&[&start("k7f3q2-014"), &request]);
    assert_eq!(
        ended,
        Err(format!(
            "could not handle the request {request}: cancel.number: expected a string, found 101"
        ))
    );
    assert_eq!(answers, [r#""started""#]);

    let request = perform(r#"{"cancelAll":{"numbers":["B-101",null],"onBehalfOf":null}}"#);
    let (ended, _) = converse_with_bookings(&[&start("k7f3q2-014"), &request]);
    assert_eq!(
        ended,
        Err(format!(
            "could not handle the request {request}: \
             cancelAll.numbers: item 1: expected a string, found null"
        ))
    );
}

#[test]
fn types_with_handles_travel_as_the_vocabulary_says_and_read_back() {
    fn there_and_back<T: ToJson + FromJson + PartialEq + std::fmt::Debug>(value: T, wire: &str) {
        assert_eq!(value.to_json().to_string(), wire);
        assert_eq!(T::from_json(&json(wire)), Ok(value));
    }

    there_and_back(
        Returned::Booked {
            number: "B-101".to_string(),
        },
        r#"{"booked":{"number":"B-101"}}"#,
    );
    there_and_back(
        Booking {
            number: "?booking-7".to_string(),
            customer: "Jane".to_string(),
        },
        r#"{"number":"?booking-7","customer":"Jane"}"#,
    );
    there_and_back(
        Calendar {
            calendar: "front desk".to_string(),
            bookings: vec!["B-101".to_string(), "B-102".to_string()],
            latest: None,
        },
        r#"{"calendar":"front desk","bookings":["B-101","B-102"],"latest":null}"#,
    );
    assert_eq!(
        Returned::from_json(&json(r#"{"booked":{"number":7}}"#)),
        Err("Returned.booked.number: expected a string, found 7".to_string())
    );
}

#[test]
fn a_handle_is_a_plain_string() {
    // No wrapper type: the field takes any `String`.
    let number: String = String::from("B-101");
    let booked = Returned::Booked { number };
    assert_eq!(booked.to_json(), json(r#"{"booked":{"number":"B-101"}}"#));
}
