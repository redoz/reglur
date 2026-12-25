import Reglur
import ReglurTests.Support

namespace ReglurTests.Laws

def counter : Reglur.Observer Nat Nat where
  name := "counter"
  sees := id

@[invariant "The counter stays below ten"]
def belowTen (value : Nat) : Prop := value < 10

@[transition "The counter never goes backwards"]
def neverLess (before after : Nat) : Prop := before ≤ after

-- A proposition can be used in a proof without decoding or executing a step.
theorem increment_never_decreases (n : Nat) : neverLess n (n + 1) :=
  Nat.le_succ n

def checks := laws_for% counter [belowTen, neverLess]

@[invariant "The counter stays below ten"]
def sameTitle (n : Nat) : Prop := n < 10

#guard (laws_for% counter [sameTitle, belowTen]).map (·.source) ==
  [some ``sameTitle, some ``belowTen]

#fails_with "must conclude a rule or law"
  @[evidence "Only a hypothesis"]
  theorem assumptionOnly (n : Nat) (h : belowTen n) : n < 10 := h
#end

#fails_with "must conclude a rule or law"
  @[evidence "Only one alternative"]
  theorem alternative (n : Nat) : belowTen n ∨ True := .inr trivial
#end

@[rule "A positive count requires confirmation."]
def confirmation (count : Nat) (answer : Bool) : Prop := count > 0 → answer = true

-- The proofs must succeed. Only publishing them as evidence should fail.
theorem positiveOnly (n : Nat) (answer : Bool) (h : n > 0) :
    confirmation n answer ↔ answer = true := by simp [confirmation, h]

#fails_with "must conclude a rule or law"
  attribute [evidence "Only positive counts"] positiveOnly
#end

theorem circular (n : Nat) (answer : Bool) :
    confirmation n answer ↔ answer = (if n > 0 then true else answer) := by
  by_cases h : n > 0 <;> simp [confirmation, h]

#fails_with "must conclude a rule or law"
  attribute [evidence "The answer depends on the proposed response"] circular
#end

theorem successorOnly (n : Nat) (answer : Bool) :
    confirmation (n + 1) answer ↔ answer = true := by simp [confirmation]

#fails_with "must conclude a rule or law"
  attribute [evidence "Only successor inputs"] successorOnly
#end

def seen (before after : Nat) : Reglur.Seen :=
  { action := none, returned := .null, announced := .null,
    before := [("counter", Lean.toJson before)], after := [("counter", Lean.toJson after)] }

def results (step : Reglur.Seen) : Except String (List (Option Bool)) :=
  checks.mapM fun law => law.check step

#guard (results (seen 8 9)).toOption == some [some true, some true]
#guard (results (seen 9 10)).toOption == some [some false, some true]
#guard (results (seen 9 8)).toOption == some [some true, some false]
#guard !(results { seen 8 9 with before := [] }).isOk
#guard !(results { seen 8 9 with after := [("counter", .null)] }).isOk

#fails_with "same view type"
  @[transition "Mismatched"]
  def mismatched (x : Nat) (y : String) : Prop := x = y.length
#end

#fails_with "one view and return Prop"
  @[invariant "Wrong kind"]
  def two (x y : Nat) : Prop := x = y
#end

#fails_with "observer shows"
  @[invariant "No empty names"]
  def named (s : String) : Prop := s ≠ ""
  def invalid := laws_for% counter [named]
#end

#fails_with "already selected"
  def repeated := laws_for% counter [belowTen, belowTen]
#end

end ReglurTests.Laws
