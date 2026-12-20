import Reglur

namespace Turnstile
open Reglur.Scenario

structure Model where
  credit : Bool := false
deriving DecidableEq

@[fixture]
def Model.prepare (_ : Model) : Reglur.Outcome Model Bool String :=
  ⟨false, [], ⟨true⟩⟩

@[action]
def Model.tap (m : Model) : Reglur.Outcome Model Bool String :=
  ⟨!m.credit, [], ⟨true⟩⟩

@[action]
def Model.enter (m : Model) : Reglur.Outcome Model Bool String :=
  ⟨m.credit, if m.credit then ["open"] else [], {}⟩

declare_actions

@[scenario "Prepaid entry"]
def prepaid : Scenario Unit := do
  prepare
  enter

def chooseStep (m : Model) : Reglur.Gen Action := do
  if m.credit then return .enter
  return ← Reglur.Gen.weighted [(0, pure Action.prepare), (3, pure Action.enter),
    (7, Reglur.Gen.oneOf [Action.tap, Action.enter, Action.tap])]

declare_rulebook "Turnstile" where
  pickAction := chooseStep
  randomScenarios := 2
  shortest := 3
  longest := 3
end Turnstile
