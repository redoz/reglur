import Reglur
import Vending.Rules

/-!
# What the machine should do

Each scenario is one behavior: it carries out actions and says what is
expected. The build checks every expectation against the rules, and stops at
the scenario whose expectations the rules do not meet. The runner then replays
the same actions on the real machine and checks, after every step, that it did
what the rules say.

Inside `expect`, `returned` and `announced` are what the latest action handed
back and announced, and `display` and `servicePanel` are what those observers
see right now.

How to read this file, top to bottom:

1. Setups that several scenarios share
2. The scenarios
3. How to pick actions for random scenarios
-/

namespace Vending

open Reglur.Scenario
open Coin Refusal Returned Notice

/-! ## 1. Setups that several scenarios share -/

/-- The machine holds six dimes and nothing else: someone bought the 60-cent
item with dimes. -/
def sixDimesInTheTubes : Scenario Unit := do
  restock (slot := 1) (count := 1)
  times 6 (insert dime)
  select 1

/-! ## 2. The scenarios -/

@[scenario "a new machine has nothing to sell"]
def nothingToSell : Scenario Unit := do
  select 1
  expect returned = refused soldOut
  expect display.available = [false, false, false, false]
  expect display.exactChangeOnly

@[scenario "paying the exact price gives no change"]
def exactPrice : Scenario Unit := do
  restock (slot := 1) (count := 2)
  times 6 (insert dime)
  expect display.credit = 60
  select 1
  expect returned = vended noCoins
  expect announced = [sold 1]
  expect display.credit = 0
  expect servicePanel.stock = [0, 1, 0, 0]
  expect servicePanel.takings = 60

@[scenario "too little credit buys nothing"]
def tooLittleCredit : Scenario Unit := do
  restock (slot := 1) (count := 2)
  insert dime
  select 1
  expect returned = refused insufficientCredit
  expect announced = []
  expect display.credit = 10

/-- Four quarters for a 60-cent item means 40 in change. A quarter and a dime
would leave 5 that cannot be paid, so the machine gives four dimes. -/
@[scenario "change that largest coin first cannot find"]
def largestCoinFirstFails : Scenario Unit := do
  sixDimesInTheTubes
  restock (slot := 1) (count := 1)
  times 4 (insert quarter)
  select 1
  expect returned = vended { nickels := 0, dimes := 4, quarters := 0 }
  expect announced = [sold 1, soldOut 1]

@[scenario "no way to make the change, so cancel"]
def noWayToMakeChange : Scenario Unit := do
  sixDimesInTheTubes
  restock (slot := 0) (count := 1)
  times 2 (insert quarter)
  select 0
  expect returned = refused cannotMakeChange
  expect display.credit = 50
  cancel
  expect returned = refunded { nickels := 0, dimes := 0, quarters := 2 }

@[scenario "the light follows the nickels"]
def lightFollowsTheNickels : Scenario Unit := do
  insert nickel
  expect announced = [exactChangeLight false]
  cancel
  expect returned = refunded { nickels := 1, dimes := 0, quarters := 0 }
  expect announced = [exactChangeLight true]

@[scenario "a refund need not be the coins that went in"]
def refundInOtherCoins : Scenario Unit := do
  sixDimesInTheTubes
  times 2 (insert nickel)
  cancel
  expect returned = refunded { nickels := 0, dimes := 1, quarters := 0 }
  expect !display.exactChangeOnly

@[scenario "a coin tube fills up"]
def tubeFillsUp : Scenario Unit := do
  quickly (times 10 (insert dime))
  insert dime
  expect returned = refused tubeFull
  expect display.credit = 100

@[scenario "selling out, and restocking"]
def sellingOutAndRestocking : Scenario Unit := do
  restock (slot := 0) (count := 1)
  insert quarter
  insert dime
  select 0
  expect announced = [sold 0, soldOut 0]
  select 0
  expect returned = refused soldOut
  restock (slot := 0) (count := 5)
  expect returned = accepted
  restock (slot := 0) (count := 1)
  expect returned = refused slotFull
  select 9
  expect returned = refused unknownSlot
  restock (slot := 9) (count := 1)
  expect returned = refused unknownSlot

@[scenario "collecting the coins"]
def collectingTheCoins : Scenario Unit := do
  sixDimesInTheTubes
  insert nickel
  collectCoins
  expect returned = refused customerHasCredit
  cancel
  collectCoins
  expect returned = collected { nickels := 0, dimes := 6, quarters := 0 }
  expect servicePanel.coins = noCoins
  expect servicePanel.takings = 0

@[scenario "collecting the coins turns the light on"]
def collectingTurnsTheLightOn : Scenario Unit := do
  restock (slot := 0) (count := 1)
  insert quarter
  times 2 (insert nickel)
  select 0
  expect !display.exactChangeOnly
  collectCoins
  expect returned = collected { nickels := 2, dimes := 0, quarters := 1 }
  expect announced = [exactChangeLight true]

/-! ## 3. Picked at random

How to choose the next action, given where the machine is. The numbers are
weights: of two things, the one with twice the weight is picked twice as often. -/

open Reglur (Gen)

def pickCoin : Gen Coin :=
  Gen.weighted [(2, pure nickel), (3, pure dime), (4, pure quarter)]

/-- Mostly a slot that exists, sometimes one that does not. -/
def pickSlot : Gen Nat :=
  Gen.weighted [(9, Gen.below slotCount), (1, pure slotCount)]

/-- A customer with enough credit for the cheapest item is more likely to buy. -/
def pickNextAction (world : World) : Gen Action :=
  Gen.weighted
    [ (40, do return .insert (← pickCoin)),
      (if world.credit ≥ 35 then 40 else 8, do return .select (← pickSlot)),
      (8, pure .cancel),
      (15, do return .restock (slot := ← pickSlot) (count := ← Gen.below 4)),
      (4, pure .collectCoins) ]

end Vending
