/-!
# Coins, and making change

Amounts are in cents.

C#: `Coin` and `Coins` in `csharp/Vending/Coins.cs`.
-/

namespace Vending

inductive Coin where
  | nickel
  | dime
  | quarter
deriving Repr, DecidableEq, Inhabited

/-- What a coin is worth. -/
def Coin.cents : Coin → Nat
  | .nickel => 5
  | .dime => 10
  | .quarter => 25

/-- A handful of coins: how many of each kind. -/
structure Coins where
  nickels : Nat
  dimes : Nat
  quarters : Nat
deriving Repr, DecidableEq

def noCoins : Coins := { nickels := 0, dimes := 0, quarters := 0 }

namespace Coins

/-- What the coins are worth together. -/
def value (coins : Coins) : Nat := 5 * coins.nickels + 10 * coins.dimes + 25 * coins.quarters

/-- How many there are of one kind. -/
def count (coins : Coins) : Coin → Nat
  | .nickel => coins.nickels
  | .dime => coins.dimes
  | .quarter => coins.quarters

/-- The coins with one more. -/
def plus (coins : Coins) : Coin → Coins
  | .nickel => { coins with nickels := coins.nickels + 1 }
  | .dime => { coins with dimes := coins.dimes + 1 }
  | .quarter => { coins with quarters := coins.quarters + 1 }

/-- The coins with some taken out. -/
def without (coins taken : Coins) : Coins := {
  nickels := coins.nickels - taken.nickels
  dimes := coins.dimes - taken.dimes
  quarters := coins.quarters - taken.quarters
}

/-- The numbers from `most` down to 0. -/
def downFrom (most : Nat) : List Nat := (List.range (most + 1)).reverse

/--
Every handful that could be taken out of these coins. The ones with the
most quarters come first, and among those the ones with the most dimes.
-/
def handfuls (coins : Coins) : List Coins :=
  (downFrom coins.quarters).flatMap fun quarters =>
    (downFrom coins.dimes).flatMap fun dimes =>
      (downFrom coins.nickels).map fun nickels => {
        nickels := nickels
        dimes := dimes
        quarters := quarters
      }

/--
The coins to pay out for an amount: the first handful worth exactly that
much. So as many quarters as possible, then as many dimes as possible, as long
as the rest can still be paid. `none` when no handful adds up.
-/
def makeChange (coins : Coins) (amount : Nat) : Option Coins :=
  coins.handfuls.find? fun handful => handful.value == amount

end Coins

/-! ## Examples -/

def oneQuarterThreeDimes : Coins := { nickels := 0, dimes := 3, quarters := 1 }

-- Largest coin first is not enough: after the quarter there is no nickel for
-- the last 5 cents, but three dimes make 30.
#guard oneQuarterThreeDimes.makeChange 30 == some { nickels := 0, dimes := 3, quarters := 0 }

-- When the quarter does work, it is used.
#guard oneQuarterThreeDimes.makeChange 35 == some { nickels := 0, dimes := 1, quarters := 1 }

-- Some amounts cannot be paid at all.
#guard oneQuarterThreeDimes.makeChange 15 == none

-- Nothing is always possible.
#guard noCoins.makeChange 0 == some noCoins

end Vending
