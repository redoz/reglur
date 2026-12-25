import Reglur

/-!
# Finding scenarios for what the written ones do not reach

What there is to reach is read from the vocabulary. The search finds the
shortest way to each thing, including one that takes the same action several
times over, and writes it out as a scenario.
-/

namespace ReglurTests.Reach

open Lean Reglur

private inductive Depth where
  | metres (n : Nat)
deriving DecidableEq

private instance : Inhabited Depth := ⟨.metres 12⟩

-- Each empty choice consumes one draw. A zero-weight branch consumes none.
#guard Id.run do
  let seed := Rng.seeded 42
  let (depth, next) := Gen.oneOf ([] : List Depth) seed
  let (adjustment, last) := Gen.weighted [(0, Gen.below 5)] next
  return depth == .metres 12 && adjustment == 0 && last.state == ((seed.below 0).2.below 0).2.state

structure Model where
  count : Nat := 0
deriving Repr, DecidableEq

inductive Why where
  | nothingToAdd
  | full
deriving Repr, DecidableEq

inductive Returned where
  | ok
  | refused (reason : Why)
deriving Repr, DecidableEq

abbrev Outcome := Reglur.Outcome Model Returned Reglur.Silent

/-- Add to the count, which holds at most 5. -/
@[action "add {amount}"]
def Model.add (model : Model) (amount : Nat) : Outcome :=
  if amount == 0 then {
    returned := .refused .nothingToAdd
    announced := []
    model := model
  }
  else if model.count + amount > 5 then {
    returned := .refused .full
    announced := []
    model := model
  }
  else {
    returned := .ok
    announced := []
    model := { count := model.count + amount }
  }

@[action "reset"]
def Model.reset (_ : Model) : Outcome := { returned := .ok, announced := [], model := {} }

declare_actions

structure Shown where
  count : Nat
  full : Bool
  last : Option Nat
deriving Repr, DecidableEq

@[observer]
def screen : Reglur.Observer Model Shown where
  name := "the screen"
  sees model := {
    count := model.count
    full := model.count == 5
    last := if model.count == 0 then none else some model.count
  }

open Reglur.Scenario

@[scenario "adding one"]
def addingOne : Scenario Unit := do
  let result ← add 1
  expect result = .ok

def pickNext (_ : Model) : Gen Action :=
  Gen.weighted [(3, pure (.add 1)), (1, pure (.add 0)), (1, pure .reset)]

declare_rulebook "counter" where
  pickAction := pickNext

/-! ## What there is to reach -/

#guard rulebook.everythingToReach
  == [
    "handed back: ok", "handed back: refused", "handed back: refused.reason is nothingToAdd",
    "handed back: refused.reason is full", "the screen: full is true", "the screen: full is false",
    "the screen: last is missing", "the screen: last is there"
  ]

-- A fresh model shows some of it before anything is done.
#guard rulebook.reachedByModel Model.fresh
  == ["the screen: full is false", "the screen: last is missing"]

-- The written scenario adds the rest of what one `add 1` gives.
def written : List (Script Action) := rulebook.recorded.filterMap fun (_, result) => result.toOption

#guard (rulebook.everythingToReach.filter fun one =>
    ! (rulebook.reachedByScripts written).contains one)
  == [
    "handed back: refused", "handed back: refused.reason is nothingToAdd",
    "handed back: refused.reason is full", "the screen: full is true"
  ]

/-! ## The search -/

def found : List (String × List Action) :=
  (rulebook.search pickNext [
    "handed back: refused.reason is nothingToAdd", "handed back: refused.reason is full",
    "the screen: full is true", "handed back: something the rules cannot do"
  ]).1

-- The nearest thing takes one action.
#guard found.lookup "handed back: refused.reason is nothingToAdd" == some [.add 0]
-- Filling the count takes the same action five times, and a sixth to be refused.
#guard found.lookup "the screen: full is true" == some (List.replicate 5 (.add 1))
#guard found.lookup "handed back: refused.reason is full" == some (List.replicate 6 (.add 1))
-- What the rules cannot do is not found.
#guard (found.lookup "handed back: something the rules cannot do").isNone

/-! ## The scenario that is written out -/

#guard rulebook.writeScenario ["handed back: refused.reason is full"] (List.replicate 6 (.add 1))
  == "/-- Found by `reach`. It reaches:\
      \n\
      \n* handed back: refused.reason is full -/\n"
    ++ "@[scenario \"reaches handed back: refused.reason is full\"]\n"
    ++ "def reachesHandedBackRefusedReasonIsFull : Scenario Unit := do\n" ++ "  times 5 (add 1)\n"
    ++ "  let result ← add 1\n" ++ "  expect result = .refused .full"

-- And it is a scenario the rules meet: this is that text.
@[scenario "reaches handed back: refused.reason is full"]
def reachesHandedBackRefusedReasonIsFull : Scenario Unit := do
  times 5 (add 1)
  let result ← add 1
  expect result = .refused .full

/-! ## Writing values as Lean -/

def types : Json := rulebook.vocabularyJson.getObjValD "types"

#guard Reach.term types (Json.mkObj [("ref", "Returned")]) (toJson (Returned.refused .full))
  == ".refused .full"
#guard Reach.term types (Json.mkObj [("ref", "Shown")]) (toJson (screen.sees { count := 2 }))
  == "{ count := 2, full := false, last := some 2 }"
#guard Reach.term types (Json.mkObj [("list", "int")]) (toJson [(-2 : Int), 3]) == "[-2, 3]"
#guard Reach.inBrackets types "int" (toJson (-2 : Int)) == "(-2)"
#guard Reach.term types "string" (toJson "two words") == "\"two words\""
#guard Reach.term types (Json.mkObj [("handle", "ticket")]) (toJson (7 : Reglur.Handle "ticket"))
  == "7"
#guard Reach.term types "string" (toJson (("Jane" : Reglur.OwnName "guest"))) == "\"Jane\""

#guard Reach.step rulebook.vocabularyJson (toJson (Action.add 3)) == "add 3"
#guard Reach.step rulebook.vocabularyJson (toJson Action.reset) == "reset"

end ReglurTests.Reach
