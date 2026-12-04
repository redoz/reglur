use std::fs;
use std::io;
use std::path::Path;
use std::str::Lines;

use crate::coins::{Coin, Coins};

/// The price of one item in each slot. Slots are numbered from 0.
pub const PRICES: [u32; 4] = [35, 60, 100, 125];

/// The most items one slot holds.
pub const SLOT_CAPACITY: u32 = 5;

/// The most coins of one kind the machine holds.
pub const TUBE_CAPACITY: u32 = 10;

const SLOT_COUNT: usize = PRICES.len();

/// Why the machine would not do something.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Refusal {
    UnknownSlot,
    SoldOut,
    InsufficientCredit,
    CannotMakeChange,
    TubeFull,
    SlotFull,
    CustomerHasCredit,
}

/// Something the machine announces to whoever is listening.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Notice {
    /// An item from this slot was sold.
    Sold { slot: usize },
    /// The last item in this slot has just been sold.
    SoldOut { slot: usize },
    /// The "exact change only" light has just gone on or off.
    ExactChangeLight { on: bool },
}

/// A coin-operated vending machine. Amounts are in cents.
///
/// A customer inserts coins to build up credit, then selects a slot or cancels.
/// Inserted coins go straight into the machine's coin tubes, and change and
/// refunds are paid out of those tubes. An operator restocks the slots and
/// collects the coins.
///
/// When the machine refuses to do something, nothing has changed and nothing
/// is announced.
///
/// A new machine is empty: no items and no coins.
#[derive(Debug, Default)]
pub struct VendingMachine {
    stock: [u32; SLOT_COUNT],
    coins: Coins,
    credit: u32,
    takings: u32,
    notices: Vec<Notice>,
}

impl VendingMachine {
    pub fn new() -> Self {
        Self::default()
    }

    /// Insert a coin. It is refused if the tube for that kind of coin is full.
    pub fn insert(&mut self, coin: Coin) -> Result<(), Refusal> {
        if self.coins.count(coin) >= TUBE_CAPACITY {
            return Err(Refusal::TubeFull);
        }

        let light_was_on = self.exact_change_only();
        self.coins = self.coins.plus(coin);
        // Full tubes are worth far less than a u32 holds, so only a machine
        // loaded from a tampered file can reach the limit. The same goes for
        // the takings.
        self.credit = self.credit.saturating_add(coin.cents());

        self.announce_light(light_was_on);
        Ok(())
    }

    /// Buy one item from a slot, and get the change. All of the credit is used
    /// up: whatever is left after the price comes back as change. Refused, in
    /// this order, if the slot does not exist, is sold out, costs more than
    /// the credit, or the machine cannot pay out the change.
    pub fn select(&mut self, slot: usize) -> Result<Coins, Refusal> {
        let price = *PRICES.get(slot).ok_or(Refusal::UnknownSlot)?;
        if self.stock[slot] == 0 {
            return Err(Refusal::SoldOut);
        }
        if self.credit < price {
            return Err(Refusal::InsufficientCredit);
        }
        let change = self
            .coins
            .make_change(self.credit - price)
            .ok_or(Refusal::CannotMakeChange)?;

        let light_was_on = self.exact_change_only();
        self.stock[slot] -= 1;
        self.coins = self.coins.without(change);
        self.credit = 0;
        self.takings = self.takings.saturating_add(price);

        self.notices.push(Notice::Sold { slot });
        if self.stock[slot] == 0 {
            self.notices.push(Notice::SoldOut { slot });
        }
        self.announce_light(light_was_on);
        Ok(change)
    }

    /// Give the customer's credit back. The coins need not be the ones that
    /// were inserted. With no credit, no coins come back.
    pub fn cancel(&mut self) -> Result<Coins, Refusal> {
        // The inserted coins are still in the tubes, so this only fails for a
        // machine loaded from a file that was tampered with.
        let refund = self
            .coins
            .make_change(self.credit)
            .ok_or(Refusal::CannotMakeChange)?;

        let light_was_on = self.exact_change_only();
        self.coins = self.coins.without(refund);
        self.credit = 0;

        self.announce_light(light_was_on);
        Ok(refund)
    }

    /// Add items to a slot. Refused if the slot does not exist or cannot hold
    /// that many more.
    pub fn restock(&mut self, slot: usize, count: u32) -> Result<(), Refusal> {
        let stock = self.stock.get_mut(slot).ok_or(Refusal::UnknownSlot)?;
        if count > SLOT_CAPACITY - *stock {
            return Err(Refusal::SlotFull);
        }

        *stock += count;
        Ok(())
    }

    /// Take every coin out of the machine and start the takings again from
    /// zero. Refused while a customer has credit.
    pub fn collect_coins(&mut self) -> Result<Coins, Refusal> {
        if self.credit > 0 {
            return Err(Refusal::CustomerHasCredit);
        }

        let light_was_on = self.exact_change_only();
        let collected = std::mem::take(&mut self.coins);
        self.takings = 0;

        self.announce_light(light_was_on);
        Ok(collected)
    }

    /// Everything the machine has announced since the last call, oldest first.
    /// An action's notices are added once it has fully taken effect.
    pub fn take_notices(&mut self) -> Vec<Notice> {
        std::mem::take(&mut self.notices)
    }

    /// How many items are left in each slot.
    pub fn stock(&self) -> &[u32] {
        &self.stock
    }

    /// The coins in the machine's tubes.
    pub fn coins(&self) -> Coins {
        self.coins
    }

    /// What the customer has inserted and not yet spent or got back.
    pub fn credit(&self) -> u32 {
        self.credit
    }

    /// What has been sold since the coins were last collected.
    pub fn takings(&self) -> u32 {
        self.takings
    }

    /// The "exact change only" light. It is on while the machine holds no
    /// nickels.
    pub fn exact_change_only(&self) -> bool {
        self.coins.nickels == 0
    }

    /// Whether a slot exists and has an item left.
    pub fn is_available(&self, slot: usize) -> bool {
        self.stock.get(slot).is_some_and(|&count| count > 0)
    }

    /// Write the machine's state to a file, so it survives a power cut.
    pub fn save(&self, path: &Path) -> io::Result<()> {
        let stock: Vec<String> = self.stock.iter().map(u32::to_string).collect();
        let saved = format!(
            "stock={}\nnickels={}\ndimes={}\nquarters={}\ncredit={}\ntakings={}\n",
            stock.join(" "),
            self.coins.nickels,
            self.coins.dimes,
            self.coins.quarters,
            self.credit,
            self.takings,
        );
        fs::write(path, saved)
    }

    /// Bring back a machine from a file written by [`save`](Self::save). It
    /// has nothing left to announce.
    ///
    /// # Errors
    ///
    /// [`io::ErrorKind::InvalidData`] when the file does not describe a
    /// possible machine, or the error from reading the file.
    pub fn load(path: &Path) -> io::Result<VendingMachine> {
        let saved = fs::read_to_string(path)?;
        Self::from_saved(&saved).ok_or_else(|| {
            io::Error::new(
                io::ErrorKind::InvalidData,
                format!("'{}' is not a saved vending machine", path.display()),
            )
        })
    }

    fn from_saved(saved: &str) -> Option<VendingMachine> {
        fn field<'a>(lines: &mut Lines<'a>, key: &str) -> Option<&'a str> {
            lines.next()?.strip_prefix(key)?.strip_prefix('=')
        }

        fn number(lines: &mut Lines<'_>, key: &str) -> Option<u32> {
            field(lines, key)?.parse().ok()
        }

        let mut lines = saved.lines();
        let stock = field(&mut lines, "stock")?
            .split(' ')
            .map(|count| count.parse().ok())
            .collect::<Option<Vec<u32>>>()?;
        let stock: [u32; SLOT_COUNT] = stock.try_into().ok()?;
        let coins = Coins {
            nickels: number(&mut lines, "nickels")?,
            dimes: number(&mut lines, "dimes")?,
            quarters: number(&mut lines, "quarters")?,
        };
        let credit = number(&mut lines, "credit")?;
        let takings = number(&mut lines, "takings")?;

        let possible = lines.next().is_none()
            && stock.iter().all(|&count| count <= SLOT_CAPACITY)
            && [coins.nickels, coins.dimes, coins.quarters]
                .iter()
                .all(|&count| count <= TUBE_CAPACITY);
        possible.then_some(VendingMachine {
            stock,
            coins,
            credit,
            takings,
            notices: Vec::new(),
        })
    }

    fn announce_light(&mut self, was_on: bool) {
        let on = self.exact_change_only();
        if on != was_on {
            self.notices.push(Notice::ExactChangeLight { on });
        }
    }
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;

    use super::*;
    use Coin::{Dime, Nickel, Quarter};

    const NO_COINS: Coins = coins(0, 0, 0);

    const SAVED: &str = "stock=1 0 3 5\nnickels=1\ndimes=2\nquarters=3\ncredit=15\ntakings=95\n";

    const fn coins(nickels: u32, dimes: u32, quarters: u32) -> Coins {
        Coins {
            nickels,
            dimes,
            quarters,
        }
    }

    fn insert_all(machine: &mut VendingMachine, inserted: &[Coin]) {
        for &coin in inserted {
            assert_eq!(machine.insert(coin), Ok(()));
        }
    }

    /// A machine that holds six dimes and nothing else: someone bought the
    /// 60-cent item with dimes.
    fn six_dimes_in_the_tubes() -> VendingMachine {
        let mut machine = VendingMachine::new();
        machine.restock(1, 1).unwrap();
        insert_all(&mut machine, &[Dime; 6]);
        assert_eq!(machine.select(1), Ok(NO_COINS));
        machine.take_notices();
        machine
    }

    /// Everything the machine remembers, including what it has yet to announce.
    fn state(machine: &VendingMachine) -> (Vec<u32>, Coins, u32, u32, Vec<Notice>) {
        (
            machine.stock().to_vec(),
            machine.coins(),
            machine.credit(),
            machine.takings(),
            machine.notices.clone(),
        )
    }

    fn assert_refused<T>(
        machine: &mut VendingMachine,
        reason: Refusal,
        action: impl FnOnce(&mut VendingMachine) -> Result<T, Refusal>,
    ) {
        let before = state(machine);
        assert_eq!(action(machine).err(), Some(reason));
        assert_eq!(state(machine), before, "a refusal changed the machine");
    }

    fn temp_file(name: &str) -> PathBuf {
        std::env::temp_dir().join(format!("vending-{}-{name}.txt", std::process::id()))
    }

    fn load_text(name: &str, text: &str) -> io::Result<VendingMachine> {
        let path = temp_file(name);
        fs::write(&path, text).unwrap();
        let loaded = VendingMachine::load(&path);
        fs::remove_file(&path).unwrap();
        loaded
    }

    #[test]
    fn a_new_machine_is_empty() {
        let mut machine = VendingMachine::default();
        assert_eq!(machine.stock(), [0, 0, 0, 0]);
        assert_eq!(machine.coins(), NO_COINS);
        assert_eq!(machine.credit(), 0);
        assert_eq!(machine.takings(), 0);
        assert!(machine.exact_change_only());
        assert!((0..=PRICES.len()).all(|slot| !machine.is_available(slot)));
        assert!(machine.take_notices().is_empty());
    }

    #[test]
    fn inserting_coins_builds_up_credit_in_the_tubes() {
        let mut machine = VendingMachine::new();
        insert_all(&mut machine, &[Quarter, Dime, Dime, Nickel]);
        assert_eq!(machine.credit(), 50);
        assert_eq!(machine.coins(), coins(1, 2, 1));
        assert_eq!(machine.takings(), 0);
    }

    #[test]
    fn a_full_tube_refuses_its_coin() {
        for coin in [Nickel, Dime, Quarter] {
            let mut machine = VendingMachine::new();
            insert_all(&mut machine, &[coin; TUBE_CAPACITY as usize]);
            assert_refused(&mut machine, Refusal::TubeFull, |machine| {
                machine.insert(coin)
            });
            assert_eq!(machine.credit(), TUBE_CAPACITY * coin.cents());
        }
    }

    #[test]
    fn only_the_full_tube_refuses() {
        let mut machine = VendingMachine::new();
        insert_all(&mut machine, &[Dime; TUBE_CAPACITY as usize]);
        assert_eq!(machine.insert(Nickel), Ok(()));
        assert_eq!(machine.insert(Quarter), Ok(()));
    }

    #[test]
    fn paying_the_exact_price_gives_no_change() {
        let mut machine = VendingMachine::new();
        machine.restock(1, 2).unwrap();
        insert_all(&mut machine, &[Dime; 6]);
        assert_eq!(machine.select(1), Ok(NO_COINS));
        assert_eq!(machine.take_notices(), [Notice::Sold { slot: 1 }]);
        assert_eq!(machine.credit(), 0);
        assert_eq!(machine.stock(), [0, 1, 0, 0]);
        assert_eq!(machine.takings(), 60);
        assert_eq!(machine.coins(), coins(0, 6, 0));
        assert!(machine.is_available(1));
    }

    #[test]
    fn change_comes_out_of_the_tubes() {
        let mut machine = VendingMachine::new();
        machine.restock(0, 2).unwrap();
        insert_all(&mut machine, &[Nickel, Dime, Quarter, Quarter]);
        assert_eq!(machine.select(0), Ok(coins(1, 0, 1)));
        assert_eq!(machine.coins(), coins(0, 1, 1));
        assert_eq!(machine.credit(), 0);
        assert_eq!(machine.takings(), 35);
    }

    #[test]
    fn select_refuses_an_unknown_slot_first() {
        let mut machine = VendingMachine::new();
        for slot in [PRICES.len(), 9, usize::MAX] {
            assert_refused(&mut machine, Refusal::UnknownSlot, |machine| {
                machine.select(slot)
            });
        }
    }

    #[test]
    fn select_refuses_a_sold_out_slot_before_looking_at_the_credit() {
        let mut machine = VendingMachine::new();
        assert_refused(&mut machine, Refusal::SoldOut, |machine| machine.select(1));

        // Two quarters for the 35-cent item would need 15 in change, which six
        // dimes cannot make. The empty slot is still what gets reported.
        let mut machine = six_dimes_in_the_tubes();
        insert_all(&mut machine, &[Quarter, Quarter]);
        assert_refused(&mut machine, Refusal::SoldOut, |machine| machine.select(0));
    }

    #[test]
    fn select_refuses_too_little_credit_before_looking_at_the_change() {
        let mut machine = VendingMachine::new();
        machine.restock(1, 2).unwrap();
        assert_refused(&mut machine, Refusal::InsufficientCredit, |machine| {
            machine.select(1)
        });

        insert_all(&mut machine, &[Quarter, Quarter, Nickel]);
        assert_refused(&mut machine, Refusal::InsufficientCredit, |machine| {
            machine.select(1)
        });
        assert_eq!(machine.credit(), 55);
    }

    #[test]
    fn select_refuses_when_the_change_cannot_be_made() {
        let mut machine = six_dimes_in_the_tubes();
        machine.restock(0, 1).unwrap();
        insert_all(&mut machine, &[Quarter, Quarter]);
        assert_refused(&mut machine, Refusal::CannotMakeChange, |machine| {
            machine.select(0)
        });
        assert_eq!(machine.credit(), 50);
        assert_eq!(machine.cancel(), Ok(coins(0, 0, 2)));
    }

    #[test]
    fn change_that_largest_coin_first_cannot_find() {
        // Four quarters for a 60-cent item means 40 in change. A quarter and a
        // dime would leave 5 that cannot be paid, so the machine gives four
        // dimes.
        let mut machine = six_dimes_in_the_tubes();
        machine.restock(1, 1).unwrap();
        insert_all(&mut machine, &[Quarter; 4]);
        assert_eq!(machine.select(1), Ok(coins(0, 4, 0)));
        assert_eq!(
            machine.take_notices(),
            [Notice::Sold { slot: 1 }, Notice::SoldOut { slot: 1 }]
        );
        assert_eq!(machine.coins(), coins(0, 2, 4));
        assert_eq!(machine.takings(), 120);
    }

    #[test]
    fn a_sale_announces_sold_then_sold_out_then_the_light() {
        let mut machine = VendingMachine::new();
        machine.restock(0, 1).unwrap();
        insert_all(&mut machine, &[Quarter, Dime, Nickel]);
        assert_eq!(
            machine.take_notices(),
            [Notice::ExactChangeLight { on: false }]
        );

        assert_eq!(machine.select(0), Ok(coins(1, 0, 0)));
        assert_eq!(
            machine.take_notices(),
            [
                Notice::Sold { slot: 0 },
                Notice::SoldOut { slot: 0 },
                Notice::ExactChangeLight { on: true },
            ]
        );
        assert!(!machine.is_available(0));
    }

    #[test]
    fn the_light_follows_the_nickels() {
        let mut machine = VendingMachine::new();
        insert_all(&mut machine, &[Dime, Quarter]);
        assert!(machine.exact_change_only());
        assert!(machine.take_notices().is_empty());

        insert_all(&mut machine, &[Nickel]);
        assert!(!machine.exact_change_only());
        assert_eq!(
            machine.take_notices(),
            [Notice::ExactChangeLight { on: false }]
        );

        insert_all(&mut machine, &[Nickel]);
        assert!(machine.take_notices().is_empty());

        assert_eq!(machine.cancel(), Ok(coins(2, 1, 1)));
        assert!(machine.exact_change_only());
        assert_eq!(
            machine.take_notices(),
            [Notice::ExactChangeLight { on: true }]
        );
    }

    #[test]
    fn the_light_says_nothing_while_a_nickel_is_left() {
        let mut machine = VendingMachine::new();
        machine.restock(0, 2).unwrap();
        insert_all(&mut machine, &[Nickel, Nickel, Nickel, Quarter]);
        machine.take_notices();

        assert_eq!(machine.select(0), Ok(coins(1, 0, 0)));
        assert_eq!(machine.take_notices(), [Notice::Sold { slot: 0 }]);

        insert_all(&mut machine, &[Nickel]);
        assert_eq!(machine.cancel(), Ok(coins(1, 0, 0)));
        assert!(!machine.exact_change_only());
        assert!(machine.take_notices().is_empty());
    }

    #[test]
    fn notices_pile_up_oldest_first_until_taken() {
        let mut machine = VendingMachine::new();
        machine.restock(0, 2).unwrap();
        insert_all(&mut machine, &[Nickel, Nickel, Quarter]);
        assert_eq!(machine.select(0), Ok(NO_COINS));
        assert_eq!(machine.collect_coins(), Ok(coins(2, 0, 1)));
        assert_eq!(
            machine.take_notices(),
            [
                Notice::ExactChangeLight { on: false },
                Notice::Sold { slot: 0 },
                Notice::ExactChangeLight { on: true },
            ]
        );
        assert!(machine.take_notices().is_empty());
    }

    #[test]
    fn a_refusal_leaves_earlier_notices_waiting() {
        let mut machine = VendingMachine::new();
        insert_all(&mut machine, &[Nickel]);
        assert_refused(&mut machine, Refusal::SoldOut, |machine| machine.select(0));
        assert_refused(&mut machine, Refusal::CustomerHasCredit, |machine| {
            machine.collect_coins()
        });
        assert_eq!(
            machine.take_notices(),
            [Notice::ExactChangeLight { on: false }]
        );
    }

    #[test]
    fn cancel_gives_the_credit_back() {
        let mut machine = VendingMachine::new();
        insert_all(&mut machine, &[Nickel]);
        assert_eq!(machine.cancel(), Ok(coins(1, 0, 0)));
        assert_eq!(machine.credit(), 0);
        assert_eq!(machine.coins(), NO_COINS);
        assert_eq!(
            machine.take_notices(),
            [
                Notice::ExactChangeLight { on: false },
                Notice::ExactChangeLight { on: true },
            ]
        );
    }

    #[test]
    fn a_refund_need_not_be_the_coins_that_went_in() {
        let mut machine = six_dimes_in_the_tubes();
        insert_all(&mut machine, &[Nickel, Nickel]);
        assert_eq!(machine.cancel(), Ok(coins(0, 1, 0)));
        assert_eq!(machine.coins(), coins(2, 5, 0));
        assert_eq!(machine.credit(), 0);
        assert_eq!(machine.takings(), 60);
        assert!(!machine.exact_change_only());
    }

    #[test]
    fn cancel_with_no_credit_hands_back_no_coins() {
        let mut machine = six_dimes_in_the_tubes();
        assert_eq!(machine.cancel(), Ok(NO_COINS));
        assert_eq!(machine.coins(), coins(0, 6, 0));
        assert!(machine.take_notices().is_empty());
    }

    #[test]
    fn cancel_refuses_when_a_tampered_machine_cannot_pay() {
        let mut machine = load_text(
            "unpayable-credit",
            &SAVED.replace("credit=15", "credit=500"),
        )
        .unwrap();
        assert_refused(&mut machine, Refusal::CannotMakeChange, |machine| {
            machine.cancel()
        });
    }

    #[test]
    fn restock_fills_a_slot_up_to_its_capacity() {
        let mut machine = VendingMachine::new();
        assert_eq!(machine.restock(2, 0), Ok(()));
        assert_eq!(machine.restock(2, 3), Ok(()));
        assert_eq!(machine.restock(2, 2), Ok(()));
        assert_eq!(machine.stock(), [0, 0, 5, 0]);
        assert!(machine.is_available(2));
        assert_eq!(machine.restock(2, 0), Ok(()));
        assert!(machine.take_notices().is_empty());
    }

    #[test]
    fn restock_refuses_more_than_the_slot_holds() {
        let mut machine = VendingMachine::new();
        assert_refused(&mut machine, Refusal::SlotFull, |machine| {
            machine.restock(0, SLOT_CAPACITY + 1)
        });

        machine.restock(0, 3).unwrap();
        for count in [3, u32::MAX - 2, u32::MAX] {
            assert_refused(&mut machine, Refusal::SlotFull, |machine| {
                machine.restock(0, count)
            });
        }
        assert_eq!(machine.stock(), [3, 0, 0, 0]);
    }

    #[test]
    fn restock_refuses_an_unknown_slot_first() {
        let mut machine = VendingMachine::new();
        for slot in [PRICES.len(), usize::MAX] {
            assert_refused(&mut machine, Refusal::UnknownSlot, |machine| {
                machine.restock(slot, 1)
            });
            assert_refused(&mut machine, Refusal::UnknownSlot, |machine| {
                machine.restock(slot, u32::MAX)
            });
        }
    }

    #[test]
    fn collecting_the_coins() {
        let mut machine = six_dimes_in_the_tubes();
        insert_all(&mut machine, &[Nickel]);
        assert_refused(&mut machine, Refusal::CustomerHasCredit, |machine| {
            machine.collect_coins()
        });

        assert_eq!(machine.cancel(), Ok(coins(1, 0, 0)));
        assert_eq!(machine.takings(), 60);
        assert_eq!(machine.collect_coins(), Ok(coins(0, 6, 0)));
        assert_eq!(machine.coins(), NO_COINS);
        assert_eq!(machine.takings(), 0);

        assert_eq!(machine.collect_coins(), Ok(NO_COINS));
    }

    #[test]
    fn collecting_the_coins_turns_the_light_on() {
        let mut machine = VendingMachine::new();
        machine.restock(0, 1).unwrap();
        insert_all(&mut machine, &[Quarter, Nickel, Nickel]);
        assert_eq!(machine.select(0), Ok(NO_COINS));
        assert!(!machine.exact_change_only());
        machine.take_notices();

        assert_eq!(machine.collect_coins(), Ok(coins(2, 0, 1)));
        assert_eq!(
            machine.take_notices(),
            [Notice::ExactChangeLight { on: true }]
        );
    }

    #[test]
    fn a_saved_machine_comes_back_the_same() {
        let mut machine = VendingMachine::new();
        machine.restock(0, 2).unwrap();
        machine.restock(2, 3).unwrap();
        machine.restock(3, 5).unwrap();
        insert_all(&mut machine, &[Quarter, Dime]);
        assert_eq!(machine.select(0), Ok(NO_COINS));
        insert_all(&mut machine, &[Nickel, Quarter]);

        let path = temp_file("round-trip");
        machine.save(&path).unwrap();
        let mut loaded = VendingMachine::load(&path).unwrap();
        fs::remove_file(&path).unwrap();

        assert_eq!(loaded.stock(), [1, 0, 3, 5]);
        assert_eq!(loaded.coins(), coins(1, 1, 2));
        assert_eq!(loaded.credit(), 30);
        assert_eq!(loaded.takings(), 35);
        assert!(!loaded.exact_change_only());
        assert!(loaded.take_notices().is_empty());

        assert!(!machine.take_notices().is_empty());
        assert_eq!(state(&loaded), state(&machine));
    }

    #[test]
    fn a_new_machine_and_a_full_one_survive_saving() {
        let mut full = VendingMachine::new();
        for slot in 0..PRICES.len() {
            full.restock(slot, SLOT_CAPACITY).unwrap();
        }
        for coin in [Nickel, Dime, Quarter] {
            insert_all(&mut full, &[coin; TUBE_CAPACITY as usize]);
        }
        full.take_notices();

        for (name, machine) in [("new", VendingMachine::new()), ("full", full)] {
            let path = temp_file(name);
            machine.save(&path).unwrap();
            let loaded = VendingMachine::load(&path).unwrap();
            fs::remove_file(&path).unwrap();
            assert_eq!(state(&loaded), state(&machine));
        }
    }

    #[test]
    fn load_reads_the_saved_format() {
        let mut machine = load_text("saved-format", SAVED).unwrap();
        assert_eq!(machine.stock(), [1, 0, 3, 5]);
        assert_eq!(machine.coins(), coins(1, 2, 3));
        assert_eq!(machine.credit(), 15);
        assert_eq!(machine.takings(), 95);
        assert!(machine.take_notices().is_empty());
    }

    #[test]
    fn load_rejects_a_file_that_is_not_a_possible_machine() {
        let bad_files = [
            String::new(),
            "not a vending machine".to_string(),
            "{\"Stock\":[1,0,3,5]}".to_string(),
            SAVED.replace("stock=1 0 3 5", "stock=1 0 3"),
            SAVED.replace("stock=1 0 3 5", "stock=1 0 3 5 0"),
            SAVED.replace("stock=1 0 3 5", "stock="),
            SAVED.replace("stock=1 0 3 5", "stock=1 0 3 6"),
            SAVED.replace("stock=1 0 3 5", "stock=1 0 -3 5"),
            SAVED.replace("stock=1 0 3 5", "stock=1,0,3,5"),
            SAVED.replace("stock=1 0 3 5", "stock=1  0 3 5"),
            SAVED.replace("nickels=1", "nickels=11"),
            SAVED.replace("dimes=2", "dimes=11"),
            SAVED.replace("quarters=3", "quarters=11"),
            SAVED.replace("nickels=1", "nickels=-1"),
            SAVED.replace("dimes=2", "dimes=-2"),
            SAVED.replace("quarters=3", "quarters=-3"),
            SAVED.replace("credit=15", "credit=-15"),
            SAVED.replace("takings=95", "takings=-95"),
            SAVED.replace("credit=15", "credit=fifteen"),
            SAVED.replace("credit=15", "credit=1.5"),
            SAVED.replace("credit=15", "credit="),
            SAVED.replace("credit=15", "credit=4294967296"),
            SAVED.replace("credit=15", "credit 15"),
            SAVED.replace("credit=15", "change=15"),
            SAVED.replace("credit=15\n", ""),
            SAVED.replace("takings=95\n", ""),
            SAVED.replace("dimes=2\nquarters=3", "quarters=3\ndimes=2"),
            format!("{SAVED}takings=95\n"),
            format!("{SAVED}\n"),
            format!("\n{SAVED}"),
        ];

        for bad in bad_files {
            let problem = load_text("bad-file", &bad).unwrap_err();
            assert_eq!(problem.kind(), io::ErrorKind::InvalidData, "{bad:?}");
        }
    }

    #[test]
    fn load_rejects_a_file_that_is_not_text() {
        let path = temp_file("not-text");
        fs::write(&path, [0xff, 0xfe, 0x00, 0x9f]).unwrap();
        let problem = VendingMachine::load(&path).unwrap_err();
        fs::remove_file(&path).unwrap();
        assert_eq!(problem.kind(), io::ErrorKind::InvalidData);
    }

    #[test]
    fn load_reports_a_missing_file_as_missing() {
        let problem = VendingMachine::load(&temp_file("never-written")).unwrap_err();
        assert_eq!(problem.kind(), io::ErrorKind::NotFound);
    }

    #[test]
    fn absurd_amounts_in_a_saved_file_do_not_overflow() {
        let saved = SAVED
            .replace("credit=15", "credit=4294967295")
            .replace("takings=95", "takings=4294967295");
        let mut machine = load_text("absurd-amounts", &saved).unwrap();
        assert_eq!(machine.insert(Nickel), Ok(()));
        assert_eq!(machine.credit(), u32::MAX);

        let saved = SAVED
            .replace("credit=15", "credit=35")
            .replace("takings=95", "takings=4294967295");
        let mut machine = load_text("absurd-takings", &saved).unwrap();
        assert_eq!(machine.select(0), Ok(NO_COINS));
        assert_eq!(machine.takings(), u32::MAX);
    }
}
