import Reglur
import Vending.Coins

/-!
# A vending machine

How to read this file, top to bottom:

1. What the machine is made of
2. The world: what the machine remembers
3. What an action hands back and announces
4. The actions
5. Who can see what

What the machine should do in particular situations is in `Scenarios.lean`.
The things that must always be true are in `Laws.lean`.

C#: `VendingMachine` in `csharp/Vending/VendingMachine.cs`.

Not described here: what happens to the machine's saved file when it is
damaged.
-/

namespace Vending

/-! ## 1. What the machine is made of -/

/-- The price of one item in each slot. Slots are numbered from 0. -/
def prices : List Nat := [35, 60, 100, 125]

def slotCount : Nat := prices.length

def priceOf (slot : Nat) : Nat := prices.getD slot 0

/-- The most items one slot holds. -/
def slotCapacity : Nat := 5

/-- The most coins of one kind the machine holds. -/
def tubeCapacity : Nat := 10

/-! ## 2. The world: what the machine remembers -/

/-- The value after each `:=` is what a new machine has: no items and no coins.
Every scenario starts from that world. -/
structure World where
  stock   : List Nat := prices.map fun _ => 0   -- how many items are left in each slot
  coins   : Coins    := noCoins   -- the coins in its tubes; inserted coins go straight in
  credit  : Nat      := 0         -- what the customer has inserted and not yet spent or got back
  takings : Nat      := 0         -- what has been sold since the coins were last collected
deriving Repr, DecidableEq

namespace World

def stockOf (world : World) (slot : Nat) : Nat := world.stock.getD slot 0

/-- The "exact change only" light. It is on while the machine holds no nickels. -/
def exactChangeOnly (world : World) : Bool := world.coins.nickels == 0

end World

/-! ## 3. What an action hands back and announces -/

inductive Refusal where
  | unknownSlot
  | soldOut
  | insufficientCredit
  | cannotMakeChange
  | tubeFull
  | slotFull
  | customerHasCredit
deriving Repr, DecidableEq

inductive Returned where
  | accepted                    -- done, with nothing to hand back
  | vended (change : Coins)     -- the product, and this change
  | refunded (coins : Coins)    -- the customer's credit, as these coins
  | collected (coins : Coins)   -- all of the machine's coins, for the operator
  | refused (reason : Refusal)
deriving Repr, DecidableEq

inductive Notice where
  | sold (slot : Nat)
  | soldOut (slot : Nat)             -- the last item in the slot has just gone
  | exactChangeLight (on : Bool)     -- the light has just gone on or off
deriving Repr, DecidableEq

/-- What an action hands back, what it announces, and the world it leaves. -/
abbrev Outcome := Reglur.Outcome World Returned Notice

/-- A refusal changes nothing and announces nothing. -/
def refuse (world : World) (reason : Refusal) : Outcome :=
  { returned := .refused reason, announced := [], world := world }

/-- The machine says so whenever an action turns the "exact change only" light
on or off. -/
def lightChange (before after : World) : List Notice :=
  if after.exactChangeOnly = before.exactChangeOnly then []
  else [.exactChangeLight after.exactChangeOnly]

/-! ## 4. The actions

In each one, `world` is the machine before the action and `after` is the
machine it leaves. -/

/-- Insert a coin. -/
@[action "insert a {coin}"]
def World.insert (world : World) (coin : Coin) : Outcome :=
  if world.coins.count coin ≥ tubeCapacity then refuse world .tubeFull
  else
    let after := { world with
      coins := world.coins.plus coin,
      credit := world.credit + coin.cents }
    { returned := .accepted, announced := lightChange world after, world := after }

/-- Buy one item from a slot. All of the credit is used up: whatever is left
after the price comes back as change. -/
@[action "select slot {slot}"]
def World.select (world : World) (slot : Nat) : Outcome :=
  if slot ≥ slotCount then refuse world .unknownSlot
  else if world.stockOf slot = 0 then refuse world .soldOut
  else if world.credit < priceOf slot then refuse world .insufficientCredit
  else
    match world.coins.makeChange (world.credit - priceOf slot) with
    | none => refuse world .cannotMakeChange
    | some change =>
      let after := { world with
        stock := world.stock.modify slot (· - 1),
        coins := world.coins.without change,
        takings := world.takings + priceOf slot,
        credit := 0 }
      { returned := .vended change,
        announced := [.sold slot] ++ (if after.stockOf slot = 0 then [.soldOut slot] else [])
          ++ lightChange world after,
        world := after }

/-- Give the customer's credit back. The coins need not be the ones that were
inserted. With no credit, no coins come back. -/
@[action "cancel"]
def World.cancel (world : World) : Outcome :=
  match world.coins.makeChange world.credit with
  | none => refuse world .cannotMakeChange   -- cannot happen: see `cancel_never_refuses`
  | some refund =>
    let after := { world with coins := world.coins.without refund, credit := 0 }
    { returned := .refunded refund, announced := lightChange world after, world := after }

/-- Add items to a slot. -/
@[action "restock slot {slot} with {count} items"]
def World.restock (world : World) (slot count : Nat) : Outcome :=
  if slot ≥ slotCount then refuse world .unknownSlot
  else if world.stockOf slot + count > slotCapacity then refuse world .slotFull
  else
    let after := { world with stock := world.stock.modify slot (· + count) }
    { returned := .accepted, announced := [], world := after }

/-- Take every coin out of the machine and start the takings again from zero. -/
@[action "collect the coins"]
def World.collectCoins (world : World) : Outcome :=
  if world.credit > 0 then refuse world .customerHasCredit
  else
    let after := { world with coins := noCoins, takings := 0 }
    { returned := .collected world.coins, announced := lightChange world after, world := after }

/-- Everything that can be done to the machine. Scenarios are made of these,
and every driver must be able to carry out each one on the real thing. -/
declare_actions

/-! ## 5. Who can see what

The world itself cannot be seen from outside. Each observer below says what
can, and every driver has to report it after each step. -/

/-- What the customer sees on the front of the machine. -/
structure Display where
  credit          : Nat
  available       : List Bool   -- for each slot, whether it has an item left
  exactChangeOnly : Bool
deriving Repr, DecidableEq

@[observer] def display : Reglur.Observer World Display where
  name := "the customer display"
  sees world :=
    { credit := world.credit,
      available := world.stock.map (· > 0),
      exactChangeOnly := world.exactChangeOnly }

/-- What the operator sees with the door open. -/
structure ServicePanel where
  stock   : List Nat
  coins   : Coins
  takings : Nat
deriving Repr, DecidableEq

@[observer] def servicePanel : Reglur.Observer World ServicePanel where
  name := "the service panel"
  sees world := { stock := world.stock, coins := world.coins, takings := world.takings }

/-- Both of the above. -/
structure Everything where
  display      : Display
  servicePanel : ServicePanel
deriving Repr, DecidableEq

/-- Everything again, after the machine has been saved to disk and started
from that file. Slow, so long setups skip it. -/
@[observer] def afterPowerCut : Reglur.Observer World Everything where
  name := "after a power cut"
  slow := true
  sees world := { display := display.sees world, servicePanel := servicePanel.sees world }

end Vending
