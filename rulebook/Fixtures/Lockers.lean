import Reglur

namespace Lockers
open Reglur.Scenario

structure Model where
  issued : Nat := 0
deriving DecidableEq

structure Receipt where
  keys : List (Reglur.Handle "locker")
  tag : Option (Reglur.Handle "tag") := none
deriving DecidableEq, Repr

@[action]
def Model.reserve (m : Model) (_owner : Reglur.OwnName "member") :
    Reglur.Outcome Model Receipt (Reglur.Handle "locker") :=
  let key : Reglur.Handle "locker" := ⟨m.issued + 1⟩
  ⟨{keys := [key]}, [key], ⟨m.issued + 1⟩⟩

@[action]
def Model.openDoor (m : Model) (key : Reglur.Handle "locker") :
    Reglur.Outcome Model Receipt (Reglur.Handle "locker") :=
  ⟨{keys := if key = 1 then [key] else []}, [], m⟩

@[action]
def Model.firstKey (m : Model) : Reglur.Outcome Model Receipt (Reglur.Handle "locker") :=
  ⟨{keys := [1]}, [], m⟩

@[action]
def Model.claim (m : Model) (notify : Bool) : Reglur.Outcome Model Receipt (Reglur.Handle "locker") :=
  let key : Reglur.Handle "locker" := ⟨m.issued + 1⟩
  ⟨{keys := []}, if notify then [key] else [], ⟨m.issued + 1⟩⟩

@[action]
def Model.issueTag (m : Model) : Reglur.Outcome Model Receipt (Reglur.Handle "locker") :=
  ⟨⟨[1], some 2⟩, [], m⟩

@[action]
def Model.scan (m : Model) (tag : Reglur.Handle "tag") :
    Reglur.Outcome Model Receipt (Reglur.Handle "locker") :=
  ⟨⟨[1], some tag⟩, [], m⟩

declare_actions

structure Ledger where
  keys : List (Reglur.Handle "locker")
deriving Repr

@[observer]
def ledger : Reglur.Observer Model Ledger where
  name := "issued keys"
  slow := true
  sees m := ⟨(List.range m.issued).map fun i => ⟨i+1⟩⟩

@[scenario "One key"]
def one : Scenario Unit := do
  openDoor 99
  reserve ⟨"Jo"⟩
  openDoor 1

def pair : Scenario Unit := together do
  reserve ⟨"Jo"⟩
  reserve ⟨"Al"⟩

@[scenario "Ledger reveals order"]
def visible : Scenario Unit := do
  pair
  openDoor 1

@[scenario "Read reveals order"]
def delayed : Scenario Unit := do
  quickly pair
  firstKey
  openDoor 1

@[scenario "Need first key"]
def ambiguous : Scenario Unit := do
  quickly pair
  openDoor 1

@[scenario "Only the announcement names the locker"]
def notice : Scenario Unit := do
  quickly (claim true)
  openDoor 1

@[scenario "Only the ledger names the locker"]
def sighting : Scenario Unit := do
  claim false
  openDoor 1

@[scenario "A tag and a locker may have the same name"]
def separateKinds : Scenario Unit := do
  reserve ⟨"Jo"⟩
  issueTag
  scan 2

declare_rulebook "Locker keys"
end Lockers
