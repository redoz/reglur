import Reglur
import ReglurTests.Support

/-!
# What the sugar says when it is used wrongly

Each block makes one mistake and checks that the error says what to do about
it.
-/

namespace ReglurTests.Mistakes

structure World where
  count : Nat := 0
deriving Repr, DecidableEq

abbrev Outcome := Reglur.Outcome World Nat Reglur.Silent

def unchanged (world : World) : Outcome := { returned := world.count, announced := [], world := world }

#fails_with "there are no rules tagged `@[action]` to gather"
  declare_actions
#end

#fails_with "must give back a `Reglur.Outcome`"
  @[action] def World.count' (world : World) : Nat := world.count
  declare_actions
#end

#fails_with "must take the world as its first input"
  @[action] def nothing : Outcome := unchanged {}
  declare_actions
#end

#fails_with "every input of the rule"
  @[action] def World.add (world : World) : Nat → Outcome := fun _ => unchanged world
  declare_actions
#end

#fails_with "put the rule in the world's namespace, as `World.bump`"
  @[action] def bump (world : World) : Outcome := unchanged world
  declare_actions
#end

#fails_with "are about different worlds"
  structure Other where
    name : String := ""
  @[action] def World.bump (world : World) : Outcome := unchanged world
  @[action] def Other.rename (other : Other) : Reglur.Outcome Other Nat Reglur.Silent :=
    { returned := 0, announced := [], world := other }
  declare_actions
#end

#fails_with "cannot be local or scoped"
  @[local action] def World.bump (world : World) : Outcome := unchanged world
#end

#fails_with "the title mentions `amount`, which is not an input of this rule: its inputs are [by]"
  @[action "bump by {amount}"]
  def World.bumpBy (world : World) («by» : Nat) : Outcome := unchanged { count := world.count + «by» }
#end

#fails_with "has a `{` that is never closed"
  @[action "bump {by"]
  def World.bumpBy (world : World) («by» : Nat) : Outcome := unchanged { count := world.count + «by» }
#end

#fails_with "has a `}` with no `{` before it"
  @[action "bump by}"]
  def World.bumpBy (world : World) («by» : Nat) : Outcome := unchanged { count := world.count + «by» }
#end

#fails_with "no actions are declared: `declare_actions` must come first"
  declare_rulebook "too early"
#end

#fails_with "no actions are declared for"
  inductive Action where
    | bump
  @[scenario "before the actions"]
  def early : Reglur.Scenario World Action Nat Reglur.Silent Unit := pure ()
#end

#fails_with "`@[scenario]` goes on a definition of type `Scenario Unit`"
  @[scenario "not a scenario"]
  def notOne : Nat := 1
#end

#fails_with "`@[observer]` goes on a definition of type `Reglur.Observer World View`"
  @[action] def World.bump (world : World) : Outcome := unchanged world
  declare_actions
  @[observer] def notOne : Nat := 1
  declare_rulebook "with a bad observer"
#end

#fails_with "sees must be a structure"
  @[action] def World.bump (world : World) : Outcome := unchanged world
  declare_actions
  @[observer] def counter : Reglur.Observer World Nat where
    name := "the counter"
    sees world := world.count
  declare_rulebook "with a plain view"
#end

#fails_with "a driver cannot be told about"
  @[action] def World.bump (world : World) : Outcome := unchanged world
  declare_actions
  structure Odd where
    rule : Nat → Nat
  @[observer] def odd : Reglur.Observer World Odd where
    name := "the odd one"
    sees _ := { rule := id }
  declare_rulebook "with a function in view"
#end

#fails_with "has a name ending in `?`"
  @[action] def World.bump (world : World) : Outcome := unchanged world
  declare_actions
  structure Maybe where
    label? : Option String
  @[observer] def maybe : Reglur.Observer World Maybe where
    name := "the label"
    sees _ := { label? := none }
  declare_rulebook "with a questionable name"
#end

/-! ## And used rightly: a rulebook that announces nothing -/

@[action] def World.bump (world : World) : Outcome :=
  unchanged { world with count := world.count + 1 }

declare_actions starting from { count := 7 }

structure Shown where
  count : Nat
deriving Repr, DecidableEq

@[observer] def counter : Reglur.Observer World Shown where
  name := "the counter"
  sees world := { count := world.count }

open Reglur.Scenario in
@[scenario "starts from the world it was told to"]
def startsAtSeven : Scenario Unit := do
  expect (← see counter).count = 7
  let result ← bump
  expect result = 8
  expect (← see counter).count = 8

declare_rulebook "silent"

#guard World.fresh == { count := 7 }
#guard rulebook.problems == []
#guard ((Lean.Json.parse (rulebook.vocabulary.getD "")).toOption.map
          fun vocabulary => ((vocabulary.getObjValD "announced").compress,
                             (vocabulary.getObjValD "returned").compress))
         == some ("null", "\"nat\"")

end ReglurTests.Mistakes
