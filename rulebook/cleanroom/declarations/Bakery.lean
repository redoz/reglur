import Reglur

namespace Bakery

structure Model where
  stock : Nat := 0
deriving DecidableEq

@[fixture "stock {loaves} loaves"]
def Model.stockShelf (m : Model) (loaves : Nat) : Reglur.Outcome Model Nat String :=
  ⟨loaves, [], { m with stock := loaves }⟩

@[action "sell {boxes} boxes of {size}; record {boxes} boxes"]
structure Sell where
  boxes : Nat
  size : Nat := 2

@[handler]
def serve (m : Model) (order : Sell) : Reglur.Outcome Model Nat String :=
  let left := m.stock - order.boxes * order.size
  ⟨left, ["sold"], ⟨left⟩⟩

@[action "return {whole} whole and {sliced} sliced"]
def Model.restock (m : Model) (whole sliced : Nat) : Reglur.Outcome Model Nat String :=
  let stock := m.stock + whole + sliced
  ⟨stock, [], ⟨stock⟩⟩

declare_actions

structure Reading where
  loaves : Nat
deriving Lean.FromJson

@[observer]
def shelf : Reglur.Observer Model Reading where
  name := "on display"
  sees m := ⟨m.stock⟩

@[observer]
def count : Reglur.Observer Model Reading where
  name := "stock count"
  slow := true
  sees m := ⟨m.stock⟩

@[scenario "Sell and restock"]
def morning : Scenario Unit := do
  stockShelf 12
  sell (boxes := 3) (size := 2)
  restock (whole := 1) (sliced := 2)

declare_rulebook "Bakery"
end Bakery
