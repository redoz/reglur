import Reglur.Syntax

namespace Sorting

structure Model where
  packed : Nat
  attempts : Nat
deriving DecidableEq

inductive Reason where
  | missing (attempt : Nat)
deriving DecidableEq, Lean.ToJson

inductive Reply where
  | packed (total : Nat) | refused (reason : Reason)
deriving DecidableEq, Lean.ToJson

inductive Notice where
  | inspected (attempt : Nat) | added (count : Nat)
deriving DecidableEq, Lean.ToJson

def minimum := 2

rules for belt : Model, handing back Reply, announcing Notice
  whenever belt.packed - before.packed ≥ minimum, announce .added (belt.packed - before.packed)
  action pack (small large : Nat) (label : Option (Nat × Nat))
    belt.attempts := belt.attempts + 1
    announce .inspected belt.attempts
    let some (rows, columns) := label else refuse .missing belt.attempts
    let count := small + large + rows * columns
    belt.packed := belt.packed + count
    hand back .packed belt.packed
end rules

end Sorting
