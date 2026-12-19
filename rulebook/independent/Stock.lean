import Reglur

namespace Stock
open Reglur.Scenario

structure Model where
  left : Nat := 9
deriving DecidableEq

@[fixture]
def Model.supply (_ : Model) (units : Nat) : Reglur.Outcome Model Bool String :=
  ⟨true, [], ⟨units⟩⟩

@[action "sell {units} to {buyer}"]
def Model.sell (m : Model) (buyer : String) (units : Nat) : Reglur.Outcome Model Bool String :=
  if units ≤ m.left then ⟨true, [buyer], ⟨m.left - units⟩⟩ else ⟨false, [], m⟩

declare_actions

structure StockView where
  units : Nat
deriving Lean.FromJson

@[observer]
def stock : Reglur.Observer Model StockView where
  name := "units on hand"
  sees m := ⟨m.left⟩

@[transition "Sales cannot replenish stock"]
def declines (a b : StockView) : Prop := b.units ≤ a.units

@[scenario "Sell while available"]
def sale : Scenario Unit := do
  supply 12
  let sold ← sell (buyer := "A") (units := 8)
  if sold then sell (buyer := "B") (units := 6)
  expect (← see stock).units = 4

@[scenario "Fresh shelf"]
def fresh : Scenario Unit := do
  expect (← see stock).units = 9
  quickly (times 2 (sell (buyer := "C") (units := 3)))
  sell (buyer := "D") (units := 3)

declare_rulebook "Shelf" where
  laws := laws_for% stock [declines]
end Stock
