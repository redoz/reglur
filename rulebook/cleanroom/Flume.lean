import Reglur.Syntax

namespace Flume

structure Model where
  water : Nat
deriving DecidableEq

inductive Reply where
  | level (litres : Nat)
deriving DecidableEq

inductive Notice where
  | rose
deriving DecidableEq

def double (amount : Nat) := amount + amount

rules for tank : Model, handing back Reply, announcing Notice
  whenever tank.water > before.water, announce .rose
  action fill (amount : Nat)
    let litres := double amount
    tank.water := tank.water + litres
    hand back .level tank.water
  action readLevel
    hand back .level tank.water
end rules

end Flume
