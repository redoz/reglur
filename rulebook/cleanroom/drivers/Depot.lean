import Reglur

namespace Depot

structure Model where
  stock : Nat := 0
deriving DecidableEq

@[fixture]
def Model.fill (m : Model) (quantity : Nat) : Reglur.Outcome Model Nat String :=
  ⟨quantity, [], {m with stock := quantity}⟩

@[action]
def Model.receive (m : Model) (quantity : Nat) (labels : List String) :
    Reglur.Outcome Model Nat String :=
  ⟨quantity, labels, ⟨m.stock + quantity⟩⟩

@[action]
def Model.countStock (m : Model) : Reglur.Outcome Model Nat String :=
  ⟨m.stock, [], m⟩

declare_actions

structure Balance where
  units : Nat
deriving Lean.FromJson

@[observer]
def audit : Reglur.Observer Model Balance where
  name := "physical count"
  slow := true
  sees m := ⟨m.stock⟩

@[observer]
def shelf : Reglur.Observer Model Balance where
  name := "on shelf"
  sees m := ⟨m.stock⟩

declare_rulebook "Depot"
end Depot
