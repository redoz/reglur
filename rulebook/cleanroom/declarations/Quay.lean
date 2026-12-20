import Reglur

namespace Quay

structure Model where
  ships : Nat := 0
deriving DecidableEq

namespace Traffic
chapter "Traffic" where
  description := "Ships entering the quay."

@[action "ships admitted: {ships}"]
def arrive (m : Model) (ships : Nat) : Reglur.Outcome Model Nat String :=
  let total := m.ships + ships
  ⟨total, [], ⟨total⟩⟩
end Traffic

declare_actions starting from { ships := 4 }

namespace Traffic
@[scenario "One arrival"]
def single : Scenario Unit := do
  Quay.arrive 1
end Traffic

declare_rulebook "Quay" where
  longest := 8
  laws := []
  shortest := 2
  randomScenarios := 0
end Quay
