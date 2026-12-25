import Reglur.Syntax

namespace ReglurTests.ActionBlocks

structure Model where
  packed : Nat
  attempts : Nat
deriving DecidableEq

inductive Reason where
  | missing (attempt : Nat)
  | empty
deriving DecidableEq

inductive Reply where
  | packed (total : Nat)
  | refused (reason : Reason)
deriving DecidableEq

inductive Notice where
  | inspected (attempt : Nat)
  | added (count : Nat)
  | full
deriving DecidableEq

rules for belt : Model, handing back Reply, announcing Notice
  whenever belt.packed - before.packed ≥ minimum, announce .added (belt.packed - before.packed)
  whenever belt.packed ≥ capacity, announce .full

  def minimum := 2
  def capacity := 8

  action pack (minimum extra : Nat) (label : Option (Nat × Nat))
    belt.attempts := belt.attempts + 1
    announce .inspected belt.attempts
    let some (rows, columns) := label else refuse .missing belt.attempts
    let count := minimum + extra + rows * columns
    refuse .empty if count = 0
    belt.packed := belt.packed + count
    hand back .packed belt.packed if belt.packed ≥ capacity
    announce .inspected belt.attempts
    hand back .packed belt.packed

  theorem missingLabel (m : Model) (a b : Nat)
      : pack m a b none = ⟨.refused (.missing (m.attempts + 1)), [], m⟩ :=
    rfl

  def previewPair (m : Model) := (pack m 0 0 (some (1, 2))).returned

  action preview
    hand back previewPair belt
end rules

#guard perform ⟨6, 1⟩ (.pack 0 0 (some (1, 2)))
  == ⟨.packed 8, [.inspected 2, .added 2, .full], ⟨8, 2⟩⟩
#guard (pack ⟨0, 0⟩ 0 0 (some (1, 1))).announced == [.inspected 1, .inspected 1]
#guard pack ⟨8, 1⟩ 0 0 (some (0, 1)) == ⟨.refused .empty, [], ⟨8, 1⟩⟩
#guard preview ⟨6, 1⟩ == ⟨.packed 8, [], ⟨6, 1⟩⟩

end ReglurTests.ActionBlocks
