import Reglur

namespace Garden
open Reglur.Scenario

@[entity plotNumber]
structure Plot where
  plotNumber : Nat
  occupied : Bool
deriving DecidableEq

structure Model where
  planted : List Nat := []
deriving DecidableEq

structure Register where
  plots : List Nat
deriving Lean.FromJson, DecidableEq

@[fixture]
def Model.prepare (_ : Model) (number : Nat) : Reglur.Outcome Model Bool String :=
  ⟨true, [], ⟨[number]⟩⟩

namespace Beds
chapter "Planting"
@[action "plant plot {number}"]
structure Plant where
  number : Nat

@[handler]
def plantPlot (m : Model) (request : Plant) : Reglur.Outcome Model Bool String :=
  if request.number ∈ m.planted then ⟨false, [], m⟩
  else ⟨true, ["planted"], ⟨request.number :: m.planted⟩⟩

namespace History
chapter "Plot history"
@[transition "Keep every planted plot"]
def kept (before after : Register) : Prop :=
  ∀ number ∈ before.plots, number ∈ after.plots

@[transition "No unrecorded additions"]
def reverseDirection (before after : Register) : Prop :=
  ∀ number ∈ after.plots, number ∈ before.plots

def bedLimit : Nat := 12

def hasRoom (r : Register) : Prop := r.plots.length < bedLimit

@[invariant "Leave room to plant"]
def space (r : Register) : Prop := hasRoom r

@[invariant "Keep each plot unique"]
def uniquePlots (r : Register) : Prop := r.plots.Nodup
end History
end Beds

declare_actions

@[observer]
def register : Reglur.Observer Model Register where
  name := "plot register"
  slow := true
  sees m := ⟨m.planted⟩

@[scenario "No duplicate planting", illustrates [Beds.History.uniquePlots]]
def duplicate : Scenario Unit := do
  prepare 7
  quickly (plant 7)
  plant 8

namespace Beds
@[scenario "Plant two plots", illustrates [History.kept]]
def two : Scenario Unit := do
  together do
    plant 1
    plant 2
  plant 3

@[evidence "Adding a plot keeps the old ones"]
theorem adding (r : Register) (n : Nat) : History.kept r ⟨n :: r.plots⟩ :=
  fun _ h => List.mem_cons_of_mem _ h
end Beds

declare_rulebook "Garden" where
  laws := laws_for% register [Beds.History.kept]
end Garden
