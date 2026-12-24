import Reglur
import ReglurTests.Support

/-!
# What the sugar says when it is used wrongly

Each block makes one mistake and checks that the error says what to do about
it.
-/

namespace ReglurTests.Mistakes

structure Model where
  count : Nat := 0
deriving Repr, DecidableEq

abbrev Outcome := Reglur.Outcome Model Nat Reglur.Silent

def unchanged (model : Model) : Outcome := { returned := model.count, announced := [], model := model }

#fails_with "there are no rules tagged `@[action]` to gather"
  declare_actions
#end

#fails_with "needs a model function tagged `@[handler]`"
  @[action] structure Reset where
  declare_actions
#end

#fails_with "already has a handler"
  @[action] structure Reset where
  @[handler] def Model.clear (m : Model) (_ : Reset) := unchanged m
  @[handler] def Model.reset (m : Model) (_ : Reset) := unchanged m
#end

#fails_with "must be a structure tagged `@[action]`"
  @[handler] def Model.unrelated (m : Model) (_ : Nat) := unchanged m
#end

#fails_with "the title mentions `amount`"
  @[action "raise by {amount}"] structure Raise where
    count : Nat
#end

#fails_with "a handler takes only the model and the action request"
  @[action] structure Reset where
  @[handler] def Model.clear (m : Model) (_ : Reset) (_ : Nat) := unchanged m
  declare_actions
#end

#fails_with "must give back a `Reglur.Outcome`"
  @[action] def Model.count' (model : Model) : Nat := model.count
  declare_actions
#end

#fails_with "must take the model as its first input"
  @[action] def nothing : Outcome := unchanged {}
  declare_actions
#end

#fails_with "every input of the rule"
  @[action] def Model.add (model : Model) : Nat → Outcome := fun _ => unchanged model
  declare_actions
#end

#fails_with "put the rule in the model's namespace, as `Model.bump`"
  @[action] def bump (model : Model) : Outcome := unchanged model
  declare_actions
#end

#fails_with "are about different models"
  structure Other where
    name : String := ""
  @[action] def Model.bump (model : Model) : Outcome := unchanged model
  @[action] def Other.rename (other : Other) : Reglur.Outcome Other Nat Reglur.Silent :=
    { returned := 0, announced := [], model := other }
  declare_actions
#end

#fails_with "cannot be local or scoped"
  @[local action] def Model.bump (model : Model) : Outcome := unchanged model
#end

#fails_with "the title mentions `amount`, which is not an input of this rule: its inputs are [by]"
  @[action "bump by {amount}"]
  def Model.bumpBy (model : Model) («by» : Nat) : Outcome := unchanged { count := model.count + «by» }
#end

#fails_with "has a `{` that is never closed"
  @[action "bump {by"]
  def Model.bumpBy (model : Model) («by» : Nat) : Outcome := unchanged { count := model.count + «by» }
#end

#fails_with "has a `}` with no `{` before it"
  @[action "bump by}"]
  def Model.bumpBy (model : Model) («by» : Nat) : Outcome := unchanged { count := model.count + «by» }
#end

#fails_with "no actions are declared: `declare_actions` must come first"
  declare_rulebook "too early"
#end

#fails_with "no actions are declared for"
  inductive Action where
    | bump
  @[scenario "before the actions"]
  def early : Reglur.Scenario Model Action Nat Reglur.Silent Unit := pure ()
#end

#fails_with "`@[scenario]` goes on a definition of type `Scenario Unit`"
  @[scenario "not a scenario"]
  def notOne : Nat := 1
#end

#fails_with "`@[observer]` goes on a definition of type `Reglur.Observer Model View`"
  @[action] def Model.bump (model : Model) : Outcome := unchanged model
  declare_actions
  @[observer] def notOne : Nat := 1
  declare_rulebook "with a bad observer"
#end

#fails_with "sees must be a structure"
  @[action] def Model.bump (model : Model) : Outcome := unchanged model
  declare_actions
  @[observer] def counter : Reglur.Observer Model Nat where
    name := "the counter"
    sees model := model.count
  declare_rulebook "with a plain view"
#end

#fails_with "a driver cannot be told about"
  @[action] def Model.bump (model : Model) : Outcome := unchanged model
  declare_actions
  structure Odd where
    rule : Nat → Nat
  @[observer] def odd : Reglur.Observer Model Odd where
    name := "the odd one"
    sees _ := { rule := id }
  declare_rulebook "with a function in view"
#end

#fails_with "has a name ending in `?`"
  @[action] def Model.bump (model : Model) : Outcome := unchanged model
  declare_actions
  structure Maybe where
    label? : Option String
  @[observer] def maybe : Reglur.Observer Model Maybe where
    name := "the label"
    sees _ := { label? := none }
  declare_rulebook "with a questionable name"
#end

/-! ## And used rightly: a rulebook that announces nothing -/

@[action] def Model.bump (model : Model) : Outcome :=
  unchanged { model with count := model.count + 1 }

declare_actions starting from { count := 7 }

#fails_with "field `laws` has already been specified"
  declare_rulebook "Duplicate before type error" where
    laws := false
    laws := []
#end

#fails_with "unknown rulebook field `colour`"
  declare_rulebook "Unknown before type error" where
    laws := false
    colour := true
#end

#fails_with "`@[scenario]` goes on a definition of type `Scenario Unit`"
  @[scenario "requires input"]
  def parameter (_ : Nat) : Scenario Unit := bump
#end

#fails_with "`@[scenario]` goes on a definition of type `Scenario Unit`"
  @[scenario "returns a count"]
  def result : Scenario Nat := bump
#end

structure Shown where
  count : Nat
deriving Repr, DecidableEq

@[observer] def counter : Reglur.Observer Model Shown where
  name := "the counter"
  sees model := { count := model.count }

open Reglur.Scenario in
@[scenario "starts from the model it was told to"]
def startsAtSeven : Scenario Unit := do
  expect (← see counter).count = 7
  let result ← bump
  expect result = 8
  expect (← see counter).count = 8

declare_rulebook "silent"

#guard Model.fresh == { count := 7 }
#guard rulebook.problems == []
#guard ((Lean.Json.parse (rulebook.vocabulary.getD "")).toOption.map
          fun vocabulary => ((vocabulary.getObjValD "announced").compress,
                             (vocabulary.getObjValD "returned").compress))
         == some ("null", "\"nat\"")

end ReglurTests.Mistakes
