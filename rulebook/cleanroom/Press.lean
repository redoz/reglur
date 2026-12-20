import Reglur.Syntax

namespace Press

structure Model where
  paper : Nat
  printed : Nat
  paused : Bool
deriving DecidableEq

inductive Reason where
  | empty | stopped | invalid
deriving DecidableEq, Lean.ToJson

inductive Reply where
  | ready | done (pages : Nat) | refused (reason : Reason)
deriving DecidableEq, Lean.ToJson

inductive Notice where
  | loaded | started | low | stopped | used (sheets : Nat)
deriving DecidableEq, Lean.ToJson

rules for press : Model, handing back Reply, announcing Notice
  whenever press.paper < before.paper, announce .used (before.paper - press.paper)
  whenever press.paper = 0, announce .low
  action printPages (copies : Nat) (pages : Nat)
    let required := copies * pages
    announce .started
    press.printed := press.printed + required
    refuse .stopped if press.paused
    refuse .invalid if required = 0
    refuse .empty if required > press.paper
    press.paper := press.paper - required
    hand back .done press.printed if press.paper = 0
    announce .low if press.paper < 3
    hand back .ready
  action refill (count : Option Nat)
    press.paused := false
    announce .loaded
    let some sheets := count else refuse .empty
    announce .low if press.paper = 0
    press.paper := press.paper + sheets
    refuse .invalid if sheets = 0
    hand back .ready
  action halt
    press.paused := true
    announce .stopped
    refuse .stopped
end rules

#guard (printPages ⟨2,5,false⟩ (copies := 1) (pages := 2)).announced == [.started,.used 2,.low]
#guard (perform ⟨0,5,true⟩ (.refill none)).model == ⟨0,5,true⟩
#guard (refill ⟨0,5,true⟩ (some 2)).announced == [.loaded,.low]
#guard (printPages ⟨1,5,true⟩ (copies := 0) (pages := 3)).returned == .refused .stopped
#guard (halt ⟨0,5,false⟩).announced == []

end Press
