import Reglur

namespace Toll
structure Model where
  total : Nat := 0

@[action] def Model.pay (m : Model) (cents : Nat) : Reglur.Outcome Model Nat String :=
  ⟨cents, [], ⟨m.total + cents⟩⟩

declare_actions

namespace Charges
def charged (price receipt : Nat) : Prop := receipt = price
@[rule "Return the amount paid"]
def paid (price receipt : Nat) : Prop := receipt = price

theorem zero : paid 0 0 ∧ charged 0 0 := ⟨rfl, rfl⟩

@[scenario "Pay the toll"]
def crossing : Scenario Unit := do
  pay 125
end Charges
end Toll
