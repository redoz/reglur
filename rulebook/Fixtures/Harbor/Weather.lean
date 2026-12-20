import Reglur

namespace Weather
structure Model where
  reports : Nat := 0
deriving DecidableEq

namespace Forecast
chapter "Departure"
@[action "receive report {number}"]
def arrive (m : Model) (number : Nat) : Reglur.Outcome Model Bool String :=
  ⟨number > m.reports,[],⟨number⟩⟩
end Forecast

declare_actions

structure Reading where
  total : Nat
deriving DecidableEq, Lean.FromJson

@[observer]
def manifest : Reglur.Observer Model Reading where
  name := "reports"
  sees m := ⟨m.reports⟩

end Weather
