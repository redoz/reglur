import Reglur
import ReglurTests.Support

/-!
# A small rulebook written with the sugar

A counter with a log. It is here to use every part of the sugar once, and
every kind of type a vocabulary can hold.
-/

namespace ReglurTests.Counter

open Reglur.Scenario
open Lean (Json)

inductive Size where
  | small
  | large
deriving Repr, DecidableEq, Inhabited

/-- Two of the same thing. A type with an input of its own. -/
structure Pair (α : Type) where
  first : α
  second : α
deriving Repr, DecidableEq

structure Model where
  count : Int := 0
  log : List String := []
deriving Repr, DecidableEq

inductive Returned where
  | ok
  | refused (reason : String)
deriving Repr, DecidableEq

/-- This rulebook announces plain text. -/
abbrev Outcome := Reglur.Outcome Model Returned String

/-- Add to the count, and maybe leave a note. -/
@[action "add {amount}, {size}, with the note {note}"]
def Model.add (model : Model) (amount : Int) (size : Size) (note : Option String) : Outcome :=
  if amount = 0 then {
    returned := .refused "nothing to add"
    announced := []
    model := model
  }
  else
    let step := if size = .large then amount * 10 else amount
    {
      returned := .ok
      announced := [s!"added {step}"]
      model := { count := model.count + step, log := model.log ++ note.toList }
    }

@[action]
def Model.reset (model : Model) : Outcome := {
  returned := .ok
  announced := if model.count = 0 then [] else ["reset"]
  model := {}
}

/-- Everything that can be done to the counter. -/
declare_actions

#guard Action.input.add (.add (-2) .large (some "first")) == some (-2, .large, some "first")
#guard (Action.input.add .reset).isNone

structure Shown where
  count : Int
  last : Option String
  log : List String
  sizes : Pair Size
  grid : List (List Nat)
deriving Repr, DecidableEq

@[observer]
def screen : Reglur.Observer Model Shown where
  name := "the screen"
  sees model := {
    count := model.count
    last := model.log.getLast?
    log := model.log
    sizes := { first := .small, second := .large }
    grid := [[1], []]
  }

structure Summary where
  count : Int
deriving Repr, DecidableEq

@[observer]
def archive : Reglur.Observer Model Summary where
  name := "the archive"
  slow := true
  sees model := { count := model.count }

/-! ## What `declare_actions` made -/

#guard (Model.fresh : Model) == {}
#guard perform {} (.add 2 .small none) == Model.add {} 2 .small none
#guard perform { count := 5 } .reset == Model.reset { count := 5 }
#guard (default : Action) == .reset || (default : Action) == .add 0 .small none

/-! ## Scenarios -/

@[scenario "adding, and what can be expected"]
def adding : Scenario Unit := do
  let result ← add 2 .small none
  expect result = .ok
  expect (← announced) = ["added 2"]
  expect (← see screen).count = 2
  expect (← see screen).count > 1 ∧ (← see screen).log = []
  expect (← see screen).last.isNone
  expect ! (← see screen).log.contains "x"
  let result ← add 0 .large (some "x")
  expect result = .refused "nothing to add"
  expect (← announced) = []
  add (size := .large) (amount := 1) (note := some "big")
  expect (← see screen).count = 12 ∧ (← see archive).count = 12
  expect (← see screen).last = some "big"
  -- the plain way still works beside the sugar
  let shown ← see screen
  expect shown.sizes.second = .large
  expectEqual (← returned) .ok

@[scenario "a quick setup, then a reset"]
def resetting : Scenario Unit := do
  quickly (times 3 (add 1 .small none))
  reset
  expect (← announced) = ["reset"]
  expect (← see screen).count = 0

/-- The rulebook the tests look at. -/
declare_rulebook "counter" where
  randomScenarios := 0

#guard rulebook.name == "counter"
#guard rulebook.scenarios.map (·.1)
  == ["adding, and what can be expected", "a quick setup, then a reset"]
#guard rulebook.observers.map (fun observer => (observer.name, observer.slow))
  == [("the screen", false), ("the archive", true)]
#guard rulebook.problems == []

-- An action reads as its title, with its inputs written the way a driver sees them.
#guard rulebook.title (.add (-2) .large (some "big")) == some "add -2, large, with the note big"
#guard rulebook.title (.add 0 .small none) == some "add 0, small, with the note null"
-- One without a title has none, and is shown as it is sent.
#guard rulebook.title .reset == none

-- A scenario leaves a script: its actions, with the quick ones marked.
#guard (rulebook.scripts.map fun script => script.steps.map (·.thorough))
  == [[true, true, true], [false, false, false, true]]

/-! ## The vocabulary -/

def vocabulary : Json := (Json.parse (rulebook.vocabulary.getD "")).toOption.getD Json.null

def part (json : Json) (path : List String) : String :=
  (path.foldl (fun inner key => inner.getObjValD key) json).compress

#guard part vocabulary ["reglur"] == "1"
#guard part vocabulary ["rulebook"] == "\"counter\""
#guard rulebook.fingerprint == (vocabulary.getObjValAs? String "fingerprint").toOption
#guard rulebook.fingerprint.isSome

#guard part vocabulary ["actions"]
  == "[{\"inputs\":[{\"name\":\"amount\",\"type\":\"int\"},{\"name\":\"size\",\"type\":{\"ref\":\"Size\"}},"
    ++ "{\"name\":\"note\",\"type\":{\"option\":\"string\"}}],\"name\":\"add\"},{\"inputs\":[],\"name\":\"reset\"}]"
#guard part vocabulary ["returned"] == "{\"ref\":\"Returned\"}"
#guard part vocabulary ["announced"] == "\"string\""
#guard part vocabulary ["observers"]
  == "[{\"name\":\"screen\",\"shownAs\":\"the \
      screen\",\"slow\":false,\"view\":{\"ref\":\"Shown\"}},"
    ++ "{\"name\":\"archive\",\"shownAs\":\"the \
      archive\",\"slow\":true,\"view\":{\"ref\":\"Summary\"}}]"

-- The type of an action is not listed: the actions are.
#guard part vocabulary ["types", "Action"] == "null"
#guard part vocabulary ["types", "Size"]
  == "{\"choice\":[{\"fields\":[],\"name\":\"small\"},{\"fields\":[],\"name\":\"large\"}]}"
#guard part vocabulary ["types", "Returned"]
  == "{\"choice\":[{\"fields\":[],\"name\":\"ok\"},"
    ++ "{\"fields\":[{\"name\":\"reason\",\"type\":\"string\"}],\"name\":\"refused\"}]}"
#guard part vocabulary ["types", "PairOfSize"]
  == "{\"record\":[{\"name\":\"first\",\"type\":{\"ref\":\"Size\"}},{\"name\":\"second\",\"type\":{\"ref\":\"Size\"}}]}"
#guard part vocabulary ["types", "Shown"]
  == "{\"record\":[{\"name\":\"count\",\"type\":\"int\"},{\"name\":\"last\",\"type\":{\"option\":\"string\"}},"
    ++ "{\"name\":\"log\",\"type\":{\"list\":\"string\"}},{\"name\":\"sizes\",\"type\":{\"ref\":\"PairOfSize\"}},"
    ++ "{\"name\":\"grid\",\"type\":{\"list\":{\"list\":\"nat\"}}}]}"

-- What travels is what Lean writes for these types. docs/vocabulary.md promises it.
#guard (Lean.toJson (Action.add (-2) .large none)).compress
  == "{\"add\":{\"amount\":-2,\"note\":null,\"size\":\"large\"}}"
#guard (Lean.toJson Action.reset).compress == "\"reset\""
#guard (Lean.toJson (Returned.refused "no")).compress == "{\"refused\":{\"reason\":\"no\"}}"
#guard (Lean.toJson (screen.sees { count := 3, log := ["a"] })).compress
  == "{\"count\":3,\"grid\":[[1],[]],\"last\":\"a\",\"log\":[\"a\"],\"sizes\":{\"first\":\"small\",\"second\":\"large\"}}"

/-! ## Scenarios the rules do not meet -/

#fails_with "the rules do not meet the scenario \"a wrong value\""
  @[scenario "a wrong value"]
  def wrongValue : Scenario Unit := do
    add 2 .small none
    expect (← see screen).count = 3
#end

#fails_with "expected:       3\n  the rules give: 2"
  @[scenario "a wrong value"]
  def wrongValue : Scenario Unit := do
    add 2 .small none
    expect (← see screen).count = 3
#end

#fails_with "after 1 steps: Counter.lean:"
  @[scenario "a wrong value"]
  def wrongValue : Scenario Unit := do
    add 2 .small none
    expect (← see screen).count = 3
#end

#fails_with "expect (← see screen).count > 5 ∧ (← see screen).log = []"
  @[scenario "a wrong condition"]
  def wrongCondition : Scenario Unit := do
    add 2 .small none
    expect (← see screen).count > 5 ∧ (← see screen).log = []
#end

#fails_with "nothing has been done yet"
  @[scenario "too early"]
  def tooEarly : Scenario Unit := do
    expect (← returned) = .ok
#end

#fails_with "nothing has been done yet, so nothing was announced"
  @[scenario "no notices yet"]
  def unread : Scenario Unit := do
    expect (← announced) = []
#end

#fails_with "after 3 steps: Counter.lean:"
  @[scenario "failure in the third iteration"]
  def exhausted : Scenario Unit := do
    times 4 do
      add 1 .small none
      expect (← see screen).count < 3
#end

#fails_with "expected:       \"ground\"\n  the rules give: \"whole\""
  @[scenario "quoted strings"]
  def quotation : Scenario Unit := do
    expect "whole" = "ground"
#end

#fails_with "it stopped here"
  @[scenario "stopping by hand"]
  def stopping : Scenario Unit := do
    add 1 .small none
    fail "it stopped here"
#end

/-! ## What a step gives back -/

-- On a line of its own a step gives back nothing. Asked, it gives back what
-- the action handed back: as a whole, or taken apart.
def givingBack : Scenario Unit := do
  add 1 .small none
  let result ← add 0 .small none
  expect result = .refused "nothing to add"
  let .refused reason ← add 0 .small none
    | fail "expected a refusal"
  expect reason = "nothing to add"
  expect (← add 2 .small none) = .ok
  times 2 (add 1 .small none)
  for amount in [1, 2] do
    add amount .small none

#guard (givingBack.record perform Model.fresh).toOption.map (·.length) == some 8

#fails_with "expected a refusal"
  @[scenario "a result that is not the one wanted"]
  def notARefusal : Scenario Unit := do
    let .refused _ ← add 1 .small none | fail "expected a refusal"
#end

-- `expect` brings nothing into reach: an observer is read with `see`.
#fails_with "of type `Reglur.Observer Model Shown`"
  @[scenario "an observer that was not read"]
  def notRead : Scenario Unit := do
    add 1 .small none
    expect screen.count = 1
#end

-- A scenario that fails is not gathered.
#guard rulebook.scenarios.length == 2

end ReglurTests.Counter
