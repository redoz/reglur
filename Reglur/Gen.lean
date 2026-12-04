/-!
# Picking things at random, repeatably

A rulebook uses these to say how to choose the next action in a random
scenario. The same seed always gives the same choices, so a scenario only
changes when the rulebook does.
-/

namespace Reglur

structure Rng where
  state : Nat

def Rng.seeded (seed : Nat) : Rng :=
  { state := (seed + 1) * 11400714819323198485 % 18446744073709551616 }

def Rng.below (r : Rng) (n : Nat) : Nat × Rng :=
  let state := (r.state * 6364136223846793005 + 1442695040888963407) % 18446744073709551616
  ((state / 4294967296) % n, { state := state })

/-- Something that is picked at random. -/
abbrev Gen := StateM Rng

namespace Gen

/-- A number from 0 up to, but not including, `n`. -/
def below (n : Nat) : Gen Nat := modifyGet fun r => r.below n

/-- True about `percent` times in a hundred. -/
def chance (percent : Nat) : Gen Bool := do
  return (← below 100) < percent

/-- One of the given values, each equally likely. -/
def oneOf {α : Type} [Inhabited α] (choices : List α) : Gen α := do
  return choices[(← below choices.length)]!

/-- One of the given ways of picking, each as likely as its weight says. -/
def weighted {α : Type} [Inhabited α] (choices : List (Nat × Gen α)) : Gen α := do
  let total := choices.foldl (fun sum choice => sum + choice.1) 0
  let rec go : Nat → List (Nat × Gen α) → Gen α
    | _, [] => return default
    | roll, (weight, pickOne) :: rest =>
      if roll < weight then pickOne else go (roll - weight) rest
  go (← below total) choices

/-- Run a picker from a seed. -/
def run {α : Type} (gen : Gen α) (seed : Nat) : α :=
  Id.run (StateT.run' gen (Rng.seeded seed))

end Gen

end Reglur
