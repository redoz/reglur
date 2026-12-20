import Reglur

namespace LibraryHold
open Reglur.Scenario

structure Model where
  patron : Option String := none
  failures : Nat := 0
deriving DecidableEq

inductive Reply where
  | reserved
  | unavailable
  | retry
  | locked
  | collected
  | expired
deriving DecidableEq, Repr

inductive Notice where
  | ready
  | watch
  | released
deriving DecidableEq, Repr

@[action] def Model.reserve (m : Model) (patron : String) : Reglur.Outcome Model Reply Notice :=
  if m.patron.isSome then ⟨.unavailable, [], m⟩
  else ⟨.reserved, [.ready], ⟨some patron, 0⟩⟩

@[action] def Model.collect (m : Model) (patron : String) (pin : Nat) :
    Reglur.Outcome Model Reply Notice :=
  if m.patron != some patron then ⟨.unavailable, [], m⟩
  else if m.failures ≥ 3 then ⟨.locked, [], m⟩
  else if pin = 4821 then ⟨.collected, [.released], {}⟩
  else if m.failures = 2 then ⟨.locked, [.watch], {m with failures := 3}⟩
  else ⟨.retry, [], {m with failures := m.failures + 1}⟩

@[action] def Model.expire (m : Model) : Reglur.Outcome Model Reply Notice :=
  if m.patron.isSome then ⟨.expired, [.released], {}⟩ else ⟨.unavailable, [], m⟩

declare_actions

structure Shelf where
  waiting : Bool
  locked : Bool

@[observer] def shelf : Reglur.Observer Model Shelf where
  name := "pickup \"desk\""
  sees m := ⟨m.patron.isSome, m.failures ≥ 3⟩

@[scenario "An empty shelf has no hold to release"]
def emptyShelf : Scenario Unit := expire

def chooseStep (m : Model) : Reglur.Gen Action := do
  let reader := "Zoë \"Z\""
  if m.patron.isNone then return .reserve reader
  match ← Reglur.Gen.below 3 with
  | 0 => return .expire
  | 1 => return .collect reader 4821
  | _ => return .collect reader 1000

declare_rulebook "Library hold" where
  pickAction := chooseStep
end LibraryHold
