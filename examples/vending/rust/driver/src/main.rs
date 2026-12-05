//! The driver for the vending machine: the program the rulebook's runner
//! talks to when it checks the real machine in the `vending` crate.
//!
//! The runner sends one action at a time. This program carries it out on a
//! real `VendingMachine` and reports what the machine handed back, what it
//! announced, and what each observer sees afterwards.

use std::fs;
use std::process::ExitCode;

use vending::VendingMachine;

// Generates the rulebook's types (`Coin`, `Coins`, `Returned`, `Display`
// and so on), the `Driver` trait and `serve`. The machine's own types of
// the same names are written `vending::Coin` in this file.
reglur_driver::rulebook!("../../vending.rulebook.json");

fn main() -> ExitCode {
    // Every run gets a machine of its own, so nothing here needs a name
    // that the run would have to keep apart from other runs.
    serve(|_run| Machine(VendingMachine::new()))
}

struct Machine(VendingMachine);

impl Driver for Machine {
    fn insert(&mut self, coin: Coin) -> Returned {
        let coin = match coin {
            Coin::Nickel => vending::Coin::Nickel,
            Coin::Dime => vending::Coin::Dime,
            Coin::Quarter => vending::Coin::Quarter,
        };
        match self.0.insert(coin) {
            Ok(()) => Returned::Accepted,
            Err(reason) => refused(reason),
        }
    }

    fn select(&mut self, slot: u32) -> Returned {
        match self.0.select(slot as usize) {
            Ok(change) => Returned::Vended {
                change: coins(change),
            },
            Err(reason) => refused(reason),
        }
    }

    fn cancel(&mut self) -> Returned {
        match self.0.cancel() {
            Ok(refund) => Returned::Refunded {
                coins: coins(refund),
            },
            Err(reason) => refused(reason),
        }
    }

    fn restock(&mut self, slot: u32, count: u32) -> Returned {
        match self.0.restock(slot as usize, count) {
            Ok(()) => Returned::Accepted,
            Err(reason) => refused(reason),
        }
    }

    fn collect_coins(&mut self) -> Returned {
        match self.0.collect_coins() {
            Ok(collected) => Returned::Collected {
                coins: coins(collected),
            },
            Err(reason) => refused(reason),
        }
    }

    fn display(&mut self) -> Display {
        display_of(&self.0)
    }

    fn service_panel(&mut self) -> ServicePanel {
        service_panel_of(&self.0)
    }

    /// Saves the machine to a file, as it does to survive a power cut, and
    /// reports what a second machine started from that file shows.
    fn after_power_cut(&mut self) -> Everything {
        // Several drivers may run at once, so each saves to a file of its own.
        let file = std::env::temp_dir().join(format!("vending-driver-{}", std::process::id()));
        self.0
            .save(&file)
            .expect("the machine should save to a temporary file");
        let restarted = VendingMachine::load(&file);
        fs::remove_file(&file).expect("the saved file should be there to delete");
        let restarted = restarted.expect("a machine should start from what another saved");

        Everything {
            display: display_of(&restarted),
            service_panel: service_panel_of(&restarted),
        }
    }

    fn announced(&mut self) -> Vec<Notice> {
        self.0.take_notices().into_iter().map(notice).collect()
    }
}

/// What the customer sees on the front of the machine.
fn display_of(machine: &VendingMachine) -> Display {
    let slots = 0..machine.stock().len();
    Display {
        credit: machine.credit(),
        available: slots.map(|slot| machine.is_available(slot)).collect(),
        exact_change_only: machine.exact_change_only(),
    }
}

/// What the operator sees with the door open.
fn service_panel_of(machine: &VendingMachine) -> ServicePanel {
    ServicePanel {
        stock: machine.stock().to_vec(),
        coins: coins(machine.coins()),
        takings: machine.takings(),
    }
}

// The rest turns the machine's own types into the rulebook's.

fn coins(coins: vending::Coins) -> Coins {
    Coins {
        nickels: coins.nickels,
        dimes: coins.dimes,
        quarters: coins.quarters,
    }
}

fn notice(notice: vending::Notice) -> Notice {
    match notice {
        vending::Notice::Sold { slot } => Notice::Sold {
            slot: slot_number(slot),
        },
        vending::Notice::SoldOut { slot } => Notice::SoldOut {
            slot: slot_number(slot),
        },
        vending::Notice::ExactChangeLight { on } => Notice::ExactChangeLight { on },
    }
}

fn refused(reason: vending::Refusal) -> Returned {
    let reason = match reason {
        vending::Refusal::UnknownSlot => Refusal::UnknownSlot,
        vending::Refusal::SoldOut => Refusal::SoldOut,
        vending::Refusal::InsufficientCredit => Refusal::InsufficientCredit,
        vending::Refusal::CannotMakeChange => Refusal::CannotMakeChange,
        vending::Refusal::TubeFull => Refusal::TubeFull,
        vending::Refusal::SlotFull => Refusal::SlotFull,
        vending::Refusal::CustomerHasCredit => Refusal::CustomerHasCredit,
    };
    Returned::Refused { reason }
}

fn slot_number(slot: usize) -> u32 {
    u32::try_from(slot).expect("the machine has only a few slots")
}
