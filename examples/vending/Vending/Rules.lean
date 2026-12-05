import Reglur
import Vending.Coins

/-!
# A vending machine

How to read this file, top to bottom:

1. What the machine is made of
2. The model: the rules' record of what the machine remembers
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

/-! ## 2. The model: the rules' record of what the machine remembers -/

/-- What the rules say the machine is remembering. The value after each `:=`
is what a fresh model has, which is what a new machine should have: no items
and no coins. Every scenario starts from a fresh model of its own. -/
structure Model where
  stock   : List Nat := prices.map fun _ => 0   -- how many items are left in each slot
  coins   : Coins    := noCoins   -- the coins in its tubes; inserted coins go straight in
  credit  : Nat      := 0         -- what the customer has inserted and not yet spent or got back
  takings : Nat      := 0         -- what has been sold since the coins were last collected
deriving Repr, DecidableEq

namespace Model

def stockOf (model : Model) (slot : Nat) : Nat := model.stock.getD slot 0

/-- The "exact change only" light. It is on while the machine holds no nickels. -/
def exactChangeOnly (model : Model) : Bool := model.coins.nickels == 0

end Model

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

/-- What an action hands back, what it announces, and the model it leaves. -/
abbrev Outcome := Reglur.Outcome Model Returned Notice

/-- A refusal changes nothing and announces nothing. -/
def refuse (model : Model) (reason : Refusal) : Outcome :=
  { returned := .refused reason, announced := [], model := model }

/-- The machine says so whenever an action turns the "exact change only" light
on or off. -/
def lightChange (before after : Model) : List Notice :=
  if after.exactChangeOnly = before.exactChangeOnly then []
  else [.exactChangeLight after.exactChangeOnly]

/-! ## 4. The actions

In each one, `model` is the model before the action and `after` is the one
the action leaves. -/

/-- Insert a coin. -/
@[action "insert a {coin}"]
def Model.insert (model : Model) (coin : Coin) : Outcome :=
  if model.coins.count coin ≥ tubeCapacity then refuse model .tubeFull
  else
    let after := { model with
      coins := model.coins.plus coin,
      credit := model.credit + coin.cents }
    { returned := .accepted, announced := lightChange model after, model := after }

/-- Buy one item from a slot. All of the credit is used up: whatever is left
after the price comes back as change. -/
@[action "select slot {slot}"]
def Model.select (model : Model) (slot : Nat) : Outcome :=
  if slot ≥ slotCount then refuse model .unknownSlot
  else if model.stockOf slot = 0 then refuse model .soldOut
  else if model.credit < priceOf slot then refuse model .insufficientCredit
  else
    match model.coins.makeChange (model.credit - priceOf slot) with
    | none => refuse model .cannotMakeChange
    | some change =>
      let after := { model with
        stock := model.stock.modify slot (· - 1),
        coins := model.coins.without change,
        takings := model.takings + priceOf slot,
        credit := 0 }
      { returned := .vended change,
        announced := [.sold slot] ++ (if after.stockOf slot = 0 then [.soldOut slot] else [])
          ++ lightChange model after,
        model := after }

/-- Give the customer's credit back. The coins need not be the ones that were
inserted. With no credit, no coins come back. -/
@[action "cancel"]
def Model.cancel (model : Model) : Outcome :=
  match model.coins.makeChange model.credit with
  | none => refuse model .cannotMakeChange   -- cannot happen: see `cancel_never_refuses`
  | some refund =>
    let after := { model with coins := model.coins.without refund, credit := 0 }
    { returned := .refunded refund, announced := lightChange model after, model := after }

/-- Add items to a slot. -/
@[action "restock slot {slot} with {count} items"]
def Model.restock (model : Model) (slot count : Nat) : Outcome :=
  if slot ≥ slotCount then refuse model .unknownSlot
  else if model.stockOf slot + count > slotCapacity then refuse model .slotFull
  else
    let after := { model with stock := model.stock.modify slot (· + count) }
    { returned := .accepted, announced := [], model := after }

/-- Take every coin out of the machine and start the takings again from zero. -/
@[action "collect the coins"]
def Model.collectCoins (model : Model) : Outcome :=
  if model.credit > 0 then refuse model .customerHasCredit
  else
    let after := { model with coins := noCoins, takings := 0 }
    { returned := .collected model.coins, announced := lightChange model after, model := after }

/-- Everything that can be done to the machine. Scenarios are made of these,
and every driver must be able to carry out each one on the real thing. -/
declare_actions

/-! ## 5. Who can see what

What a real machine remembers cannot be seen from outside. Each observer below
says what can, and every driver has to report it after each step. -/

/-- What the customer sees on the front of the machine. -/
structure Display where
  credit          : Nat
  available       : List Bool   -- for each slot, whether it has an item left
  exactChangeOnly : Bool
deriving Repr, DecidableEq

@[observer] def display : Reglur.Observer Model Display where
  name := "the customer display"
  sees model :=
    { credit := model.credit,
      available := model.stock.map (· > 0),
      exactChangeOnly := model.exactChangeOnly }

/-- What the operator sees with the door open. -/
structure ServicePanel where
  stock   : List Nat
  coins   : Coins
  takings : Nat
deriving Repr, DecidableEq

@[observer] def servicePanel : Reglur.Observer Model ServicePanel where
  name := "the service panel"
  sees model := { stock := model.stock, coins := model.coins, takings := model.takings }

/-- Both of the above. -/
structure Everything where
  display      : Display
  servicePanel : ServicePanel
deriving Repr, DecidableEq

/-- Everything again, after the machine has been saved to disk and started
from that file. Slow, so long setups skip it. -/
@[observer] def afterPowerCut : Reglur.Observer Model Everything where
  name := "after a power cut"
  slow := true
  sees model := { display := display.sees model, servicePanel := servicePanel.sees model }

end Vending
