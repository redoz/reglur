import Reglur.Syntax

namespace CanalGate

structure Model where
  water : Nat
deriving DecidableEq

inductive Reply where
  | level (litres : Nat)
deriving DecidableEq

inductive Notice where
  | rose | full
deriving DecidableEq

rules for tank : Model, handing back Reply, announcing Notice
  whenever tank.water > before.water, announce .rose
  whenever tank.water ≥ capacity, announce .full

  def capacity := 8
  namespace Measures
  def double (amount : Nat) := amount + amount
  end Measures

  /-- Admit two measures of water. -/
  action fill (amount : Nat)
    tank.water := tank.water + Measures.double amount
    hand back .level tank.water

  theorem fillsTwoMeasures (water amount : Nat) :
      (fill ⟨water⟩ amount).model.water = water + (amount + amount) := rfl

  def afterFill (tank : Model) := (fill tank 1).model.water

  action preview
    hand back .level (afterFill tank)
/-- Requests for the gate. -/
end rules

end CanalGate
