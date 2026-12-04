//! A coin-operated vending machine. Amounts are in cents.
//!
//! A customer inserts coins to build up credit, then selects a slot or cancels.
//! Inserted coins go straight into the machine's coin tubes, and change and
//! refunds are paid out of those tubes. An operator restocks the slots and
//! collects the coins.

mod coins;
mod machine;

pub use coins::{Coin, Coins};
pub use machine::{Notice, Refusal, VendingMachine, PRICES, SLOT_CAPACITY, TUBE_CAPACITY};
