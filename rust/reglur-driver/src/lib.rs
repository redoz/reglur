//! What a Reglur driver needs.
//!
//! Reglur checks a system under test (SUT) against a rulebook: a description of how
//! it should behave. The rulebook's runner works through scenarios. For each
//! step it asks a driver, a small program written in the SUT's own
//! language, to carry out an action on the SUT and to report
//! what happened. `docs/vocabulary.md` describes that conversation and the
//! vocabulary file a driver is built from.
//!
//! A driver in Rust is a `main.rs` like this:
//!
//! ```text
//! reglur_driver::rulebook!("../vending.rulebook.json");
//!
//! struct Machine(vending::VendingMachine);
//!
//! impl Driver for Machine {
//!     // One method for each action and for each observer in the rulebook,
//!     // written by calling the SUT.
//! }
//!
//! fn main() -> std::process::ExitCode {
//!     serve(|_run| Machine(vending::VendingMachine::new()))
//! }
//! ```
//!
//! [`rulebook!`] generates the rulebook's types, the `Driver` trait and
//! `serve` from the vocabulary file. The rest of this crate is what the
//! generated code runs on: [`Json`], the conversation in [`converse`] and
//! [`serve`], and the way values travel in [`wire`].
//!
//! The closure given to `serve` makes a fresh SUT at the start of every
//! scenario, and is told which [`Run`] is starting. A vending machine made
//! for one run needs nothing from it. On a SUT that other runs are using at
//! the same time, a driver uses the run to make its own calendar, users and
//! so on, with names that cannot collide: `run.name("Jane")` is
//! `Jane-k7f3q2-014` in one run and `Jane-k7f3q2-015` in the next. The run's
//! id is also what to search the SUT's logs for afterwards.
//!
//! The runner gives each step a time limit. If no answer has come a little
//! after that time, it stops the driver from outside and reports the
//! scenario as cut short. The generated `Driver` trait has a method `limit`
//! that is told the limit before each action is carried out, and that does
//! nothing unless a driver writes its own. A driver whose calls into the SUT
//! may block stores the limit there and uses it as their timeout, so that it
//! can give up in good order: it returns an error or panics when the time is
//! up, which ends the driver with a message.
//!
//! Some values are handles: names that the SUT chooses, such as a booking
//! number or an order id. A handle is a `String` in the generated code. One
//! that the SUT never gave out arrives as text beginning with `?`, such as
//! `?booking-7`, and the SUT should be asked about it as about any name it
//! does not know.

mod conversation;
#[path = "../../reglur-driver-macros/src/json.rs"]
mod json;
mod run;
pub mod wire;

pub use conversation::{converse, serve, Performed, Session, Sighting};
pub use json::Json;
pub use reglur_driver_macros::rulebook;
pub use run::Run;
