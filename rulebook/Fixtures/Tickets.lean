import Reglur

namespace Tickets
open Reglur.Scenario

structure Model where
  issued : Nat := 0
deriving DecidableEq

@[action]
def Model.takeNumber (m : Model) (customer : Reglur.OwnName "customer") :
    Reglur.Outcome Model (Reglur.Handle "ticket") String :=
  ⟨⟨m.issued + 1⟩, [customer.text], ⟨m.issued + 1⟩⟩

@[action]
def Model.callNumber (m : Model) (ticket : Reglur.Handle "ticket") :
    Reglur.Outcome Model (Reglur.Handle "ticket") String :=
  ⟨ticket, ["called"], m⟩

declare_actions

def visit (customer : String) : Scenario Unit := do
  takeNumber ⟨customer⟩
  callNumber 1

@[scenario "Walk in"]
def walkIn : Scenario Unit := visit "Jo"

@[scenario "Booked visit"]
def booked : Scenario Unit := visit "Al"

@[scenario "Walk in with a companion"]
def pair : Scenario Unit := do
  visit "Jo"
  takeNumber ⟨"Al"⟩
  callNumber 2

@[scenario "Booked visit"]
def another : Scenario Unit := visit "Jo"

@[scenario "Walk in"]
def repeatVisit : Scenario Unit := visit "Al"

def chooseStep (_ : Model) : Reglur.Gen Action := pure (.takeNumber ⟨"Jo"⟩)

declare_rulebook "Tickets" where
  pickAction := chooseStep
  randomScenarios := 5
  shortest := 2
  longest := 2
end Tickets
