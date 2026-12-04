/// A coin the machine accepts.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Coin {
    Nickel,
    Dime,
    Quarter,
}

impl Coin {
    /// What the coin is worth, in cents.
    pub fn cents(self) -> u32 {
        match self {
            Coin::Nickel => 5,
            Coin::Dime => 10,
            Coin::Quarter => 25,
        }
    }
}

/// A handful of coins: how many of each kind.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct Coins {
    pub nickels: u32,
    pub dimes: u32,
    pub quarters: u32,
}

impl Coins {
    /// What the coins are worth together, in cents.
    pub fn value(&self) -> u32 {
        self.nickels * Coin::Nickel.cents()
            + self.dimes * Coin::Dime.cents()
            + self.quarters * Coin::Quarter.cents()
    }

    /// How many there are of one kind.
    pub fn count(&self, coin: Coin) -> u32 {
        match coin {
            Coin::Nickel => self.nickels,
            Coin::Dime => self.dimes,
            Coin::Quarter => self.quarters,
        }
    }

    /// The coins to pay out for `amount` cents, taken from these: as many
    /// quarters as possible, then as many dimes as possible, as long as the
    /// rest can still be paid. `None` when no combination adds up.
    pub fn make_change(&self, amount: u32) -> Option<Coins> {
        let nickel = Coin::Nickel.cents();
        let dime = Coin::Dime.cents();
        let quarter = Coin::Quarter.cents();
        if !amount.is_multiple_of(nickel) {
            return None;
        }

        // Taking the largest coins first without ever going back is not enough:
        // 30 cents from one quarter and three dimes is three dimes.
        for quarters in (0..=self.quarters.min(amount / quarter)).rev() {
            let after_quarters = amount - quarters * quarter;
            // Fewer dimes would only need more nickels, so the most dimes that
            // fit is the only number worth trying.
            let dimes = self.dimes.min(after_quarters / dime);
            let nickels = (after_quarters - dimes * dime) / nickel;
            if nickels <= self.nickels {
                return Some(Coins {
                    nickels,
                    dimes,
                    quarters,
                });
            }
        }

        None
    }

    /// The coins with one more.
    pub(crate) fn plus(self, coin: Coin) -> Coins {
        let mut coins = self;
        match coin {
            Coin::Nickel => coins.nickels += 1,
            Coin::Dime => coins.dimes += 1,
            Coin::Quarter => coins.quarters += 1,
        }
        coins
    }

    /// The coins with some taken out.
    pub(crate) fn without(self, taken: Coins) -> Coins {
        Coins {
            nickels: self.nickels - taken.nickels,
            dimes: self.dimes - taken.dimes,
            quarters: self.quarters - taken.quarters,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn coins(nickels: u32, dimes: u32, quarters: u32) -> Coins {
        Coins {
            nickels,
            dimes,
            quarters,
        }
    }

    /// The rule as the specification states it: of every handful that could be
    /// taken out, most quarters first and then most dimes, the first one worth
    /// exactly the amount.
    fn first_handful_worth(tubes: Coins, amount: u32) -> Option<Coins> {
        for quarters in (0..=tubes.quarters).rev() {
            for dimes in (0..=tubes.dimes).rev() {
                for nickels in (0..=tubes.nickels).rev() {
                    let handful = coins(nickels, dimes, quarters);
                    if handful.value() == amount {
                        return Some(handful);
                    }
                }
            }
        }
        None
    }

    #[test]
    fn coins_are_worth_their_face_value() {
        assert_eq!(Coin::Nickel.cents(), 5);
        assert_eq!(Coin::Dime.cents(), 10);
        assert_eq!(Coin::Quarter.cents(), 25);
    }

    #[test]
    fn a_handful_knows_its_value_and_counts() {
        let handful = coins(1, 2, 3);
        assert_eq!(handful.value(), 100);
        assert_eq!(handful.count(Coin::Nickel), 1);
        assert_eq!(handful.count(Coin::Dime), 2);
        assert_eq!(handful.count(Coin::Quarter), 3);
        assert_eq!(Coins::default().value(), 0);
    }

    #[test]
    fn largest_coin_first_is_not_enough() {
        assert_eq!(coins(0, 3, 1).make_change(30), Some(coins(0, 3, 0)));
    }

    #[test]
    fn the_quarter_is_used_when_it_works() {
        assert_eq!(coins(0, 3, 1).make_change(35), Some(coins(0, 1, 1)));
    }

    #[test]
    fn some_amounts_cannot_be_paid() {
        assert_eq!(coins(0, 3, 1).make_change(15), None);
        assert_eq!(coins(0, 3, 1).make_change(60), None);
        assert_eq!(Coins::default().make_change(5), None);
        assert_eq!(coins(10, 10, 10).make_change(u32::MAX), None);
    }

    #[test]
    fn nothing_is_always_possible() {
        assert_eq!(Coins::default().make_change(0), Some(Coins::default()));
        assert_eq!(coins(4, 4, 4).make_change(0), Some(Coins::default()));
    }

    #[test]
    fn an_amount_that_is_not_a_multiple_of_five_cannot_be_paid() {
        assert_eq!(coins(10, 10, 10).make_change(7), None);
        assert_eq!(coins(10, 10, 10).make_change(u32::MAX - 1), None);
    }

    #[test]
    fn make_change_agrees_with_trying_every_handful() {
        for nickels in 0..=4 {
            for dimes in 0..=4 {
                for quarters in 0..=4 {
                    let tubes = coins(nickels, dimes, quarters);
                    for amount in (0..=200).step_by(5) {
                        assert_eq!(
                            tubes.make_change(amount),
                            first_handful_worth(tubes, amount),
                            "{amount} cents from {tubes:?}"
                        );
                    }
                }
            }
        }
    }
}
