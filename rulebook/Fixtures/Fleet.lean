import Reglur

namespace Fleet
open Reglur.Scenario

@[value]
inductive Phase where
  | ready | out | retired
deriving DecidableEq, Lean.FromJson

@[entity code]
structure Station where
  code : Nat
deriving DecidableEq, Lean.FromJson

@[entity number]
structure Bike where
  number : Nat
  home : Nat
  phase : Phase
deriving DecidableEq, Lean.FromJson

@[domain]
structure Register where
  stations : List Station
  bikes : List Bike
deriving DecidableEq, Lean.FromJson

namespace Hire
chapter "Bike hire"

@[relationship (per bike := .exactly 1) (per station := .between 1 2)]
def basedAt (bike : Bike) (station : Station) : Prop := bike.home = station.code

instance (b : Bike) (s : Station) : Decidable (basedAt b s) := by unfold basedAt; infer_instance

@[lifecycle Bike.phase]
def service : Reglur.Lifecycle Phase where
  initial := .ready
  terminal := [.retired]
  transitions := [(.ready,.out),(.out,.ready),(.ready,.retired)]

@[invariant "Each bike has a home and each station has one or two bikes"]
def assigned (r : Register) : Prop := domain_valid% r [basedAt]

@[transition "Keep every hire within the service lifecycle"]
def permitted (a b : Register) : Prop := domain_step% a b [service]

@[invariant "Station codes and bike numbers are unique"]
def identified (r : Register) : Prop := domain_valid% r []

example (r : Register) : domain_step% r ⟨[],[]⟩ [service] := by
  unfold Reglur.Domain.follows
  rfl

example (r : Register) (h : identified r) :
    let remaining := { r with bikes := [] }
    domain_valid% remaining [] := ⟨h.1, List.nodup_nil⟩

@[evidence "A valid assignment identifies every station and bike"]
theorem identities (r : Register) (valid : assigned r) : identified r := valid.1.1

end Hire

structure Model where
  fleet : Register := ⟨[⟨1⟩],[⟨5,1,.ready⟩]⟩
deriving DecidableEq

@[action "hire bike {number}"]
def Model.hire (m : Model) (number : Nat) : Reglur.Outcome Model Bool String :=
  let bikes := m.fleet.bikes.map fun b => if b.number = number then { b with phase := .out } else b
  let next : Register := {m.fleet with bikes}
  if domain_valid% next [Hire.basedAt] ∧ domain_step% m.fleet next [Hire.service] ∧ next ≠ m.fleet
    then ⟨true,[],⟨next⟩⟩ else ⟨false,[],m⟩

declare_actions

@[observer]
def stationList : Reglur.Observer Model Register where
  name := "fleet"
  sees := Model.fleet

@[scenario "A bike already out cannot be hired again", illustrates [Hire.permitted]]
def twice : Scenario Unit := do
  let first ← hire 5
  expect first = true
  let second ← hire 5
  expect second = false

declare_rulebook "Fleet" where
  laws := laws_for% stationList [Hire.assigned,Hire.permitted]
end Fleet
