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
//!     serve(|| Machine(vending::VendingMachine::new()))
//! }
//! ```
//!
//! [`rulebook!`] generates the rulebook's types, the `Driver` trait and
//! `serve` from the vocabulary file. The rest of this crate is what the
//! generated code runs on: [`Json`], the conversation in [`converse`] and
//! [`serve`], and the way values travel in [`wire`].

mod conversation;
#[path = "../../reglur-driver-macros/src/json.rs"]
mod json;
pub mod wire;

pub use conversation::{converse, serve, Performed, Session, Sighting};
pub use json::Json;
pub use reglur_driver_macros::rulebook;
