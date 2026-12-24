import Reglur

def ReglurTests.disputed (price receipt : Nat) : Prop := receipt = price

namespace ReglurTests.Imports

@[rule "Return the amount paid"]
def paid (price receipt : Nat) : Prop := receipt = price

def charged (price receipt : Nat) : Prop := receipt = price

theorem zero : paid 0 0 ∧ charged 0 0 ∧ paid 0 0 := ⟨rfl, rfl, rfl⟩

end ReglurTests.Imports
