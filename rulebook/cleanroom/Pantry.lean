import Reglur.Syntax

namespace Pantry

structure Model where
  stock : Nat
  held : Nat
deriving DecidableEq

inductive Reason where
  | shortage (missing : Nat)
  | invalid
deriving DecidableEq, Lean.ToJson

inductive Reply where
  | reserved (remaining : Nat) | refused (reason : Reason)
deriving DecidableEq, Lean.ToJson

inductive Notice where
  | requested (units : Nat)
  | exhausted
deriving DecidableEq, Lean.ToJson

rules for shelf : Model, handing back Reply, announcing Notice
  action reserve (amount : Nat)
    let remaining := shelf.stock - amount
    announce .requested amount
    shelf.held := shelf.held + amount
    shelf.stock := remaining
    announce .exhausted if shelf.stock = 0
    refuse .invalid if amount = 0
    refuse .shortage (shelf.held - before.held - before.stock) if amount > before.stock
    hand back .reserved shelf.stock
end rules

example (stock held amount : Nat) (tooMany : amount > stock) :
    (reserve ⟨stock,held⟩ amount).model = ⟨stock,held⟩ := by
  have positive : amount ≠ 0 := by omega
  simp [reserve, positive, tooMany]

#guard (reserve ⟨2,1⟩ 5).returned == .refused (.shortage 3)
#guard (reserve ⟨2,1⟩ 5).announced == []

end Pantry
