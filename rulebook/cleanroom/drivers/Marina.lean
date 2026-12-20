import Reglur

namespace Marina
open Reglur.Scenario

def berthKind := "berth"
abbrev Berth := Reglur.Handle berthKind
abbrev Sailor := Reglur.OwnName "sailor"

structure Model where
  issued : List (Sailor × Berth) := []
deriving DecidableEq

@[action] def Model.issue (m : Model) (owner : Sailor) :
    Reglur.Outcome Model (Option Berth) Sailor :=
  let berth : Berth := ⟨m.issued.length + 1⟩
  ⟨some berth, [owner], ⟨(owner, berth) :: m.issued⟩⟩

@[action] def Model.locate (m : Model) (berth : Berth) :
    Reglur.Outcome Model (Option Berth) Sailor :=
  ⟨if m.issued.any (·.2 == berth) then some berth else none, [], m⟩

@[action] def Model.lookup (m : Model) (owner : Sailor) :
    Reglur.Outcome Model (Option Berth) Sailor :=
  ⟨m.issued.lookup owner, [], m⟩

declare_actions

@[scenario "Return to the marina"]
def returnVisit : Scenario Unit := do
  locate 7
  issue ⟨"Jo"⟩
  locate 1
  lookup ⟨"Jo"⟩
  issue ⟨"Jo"⟩
  lookup ⟨"Jo"⟩
  locate 1

@[scenario "Fresh register"]
def fresh : Scenario Unit := do
  lookup ⟨"Jo"⟩
  locate 1

declare_rulebook "Marina"
end Marina
