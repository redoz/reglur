import Reglur
import ReglurTests.Support

/-!
# Steps taken together

A scenario with `together` is checked once for every model its steps could
have left, and leaves one script with one step for the whole group.
-/

namespace ReglurTests.Together

open Lean Reglur

structure Model where
  count : Nat := 0
deriving Repr, DecidableEq

abbrev Outcome := Reglur.Outcome Model Nat String

/-- Add to the count. Hands back the new count. -/
@[action "add {amount}"]
def Model.add (model : Model) (amount : Nat) : Outcome := {
  returned := model.count + amount
  announced := [s!"added {amount}"]
  model := { count := model.count + amount }
}

/-- Double the count. Hands back the new count. -/
@[action "double"]
def Model.double (model : Model) : Outcome := {
  returned := model.count * 2
  announced := ["doubled"]
  model := { count := model.count * 2 }
}

/-- Set the count, but only while it is still 0. Hands back the count. -/
@[action "claim {amount}"]
def Model.claim (model : Model) (amount : Nat) : Outcome :=
  if model.count == 0 then {
    returned := amount
    announced := [s!"claimed {amount}"]
    model := { count := amount }
  }
  else {
    returned := model.count
    announced := []
    model := model
  }

declare_actions

structure Shown where
  count : Nat
deriving Repr, DecidableEq

@[observer]
def screen : Reglur.Observer Model Shown where
  name := "the screen"
  sees model := { count := model.count }

open Reglur.Scenario

/-! ## The models several actions can leave -/

def countsAfter (actions : List Action) : Option (List Nat) :=
  (modelsAfter perform Model.fresh actions).map fun left => (left.map (·.1.count)).mergeSort

#guard countsAfter [.add 1, .double] == some [1, 2]
-- Six orders, one model: the orders are not counted, the models are.
#guard countsAfter [.add 1, .add 2, .add 3] == some [6]
-- Twenty after the same thing: whoever comes first has it, so twenty models.
#guard countsAfter ((List.range 20).map fun place => .claim (place + 1))
  == some ((List.range 20).map (· + 1))
-- Twenty that all change the model can happen in too many ways to look at.
#guard countsAfter ((List.range 20).map fun place => .add (2 ^ place)) == none
#guard countsAfter ((List.range 10).map fun place => .add (2 ^ place)) == some [1023]

/-! ## What holds in every order passes -/

/-- Adding then doubling gives 2. Doubling then adding gives 1. -/
@[scenario "adding and doubling at the same moment"]
def eitherOrder : Scenario Unit := do
  together do
    add 1
    double
  expect (← see screen).count ≥ 1
  expect (← see screen).count = 1 ∨ (← see screen).count = 2
  add 10

-- One step for the group, then the step after it.
#guard (eitherOrder.record perform Model.fresh).toOption.map (·.map (·.actions))
  == some [[.add 1, .double], [.add 10]]

@[scenario "twenty claims at the same moment"]
def twentyClaims : Scenario Unit := do
  together do
    for place in List.range 20 do
      claim (place + 1)
  expect (← see screen).count ≥ 1 ∧ (← see screen).count ≤ 20

/-! ## What holds in only one order does not -/

#fails_with "when the steps taken together happen in the order 2, 1"
  @[scenario "only one order"]
  def onlyOneOrder : Scenario Unit := do
    together do
      add 1
      double
    expect (← see screen).count = 2
#end

#fails_with "the rules give: 1"
  @[scenario "only one order"]
  def onlyOneOrder : Scenario Unit := do
    together do
      add 1
      double
    expect (← see screen).count = 2
#end

-- Two groups: the message names the order of each.
#fails_with "in the order 1, 2; then 2, 1"
  @[scenario "two groups"]
  def twoGroups : Scenario Unit := do
    together do
      add 1
      double
    together do
      add 1
      double
    expect (← see screen).count ≠ 5
#end

/-! ## What cannot be done with `together` -/

#fails_with "inside `together` a step cannot be asked what it handed back"
  @[scenario "asking inside"]
  def askingInside : Scenario Unit := do
    together do
      let _ ← add 1
      double
#end

#fails_with "the latest steps were taken together, so no one thing was handed back"
  @[scenario "asking afterwards"]
  def askingAfterwards : Scenario Unit := do
    together do
      add 1
      double
    expect (← returned) = 2
#end

#fails_with "`together` needs at least two steps"
  @[scenario "alone"]
  def alone : Scenario Unit := do
    together do
      add 1
#end

#fails_with "`together` cannot be used inside `together`"
  @[scenario "nested"]
  def nested : Scenario Unit := do
    together do
      add 1
      together do
        add 2
        double
#end

#fails_with "there is no one list of steps to replay"
  @[scenario "what comes next depends on the order"]
  def dependsOnTheOrder : Scenario Unit := do
    together do
      add 1
      double
    if (← see screen).count = 2 then
      add 5
#end

/-! ## What the runner makes of it -/

declare_rulebook "together"

#guard Id.run do
  let .ok (story :: _) := rulebook.examples
    | return false
  let .arr #[group, later] := story.getObjValD "steps"
    | return false
  return [group, later].all fun step =>
    !(step.getObjVal? "response").isOk && step.getObjValD "views" == .arr #[]
      && (step.getObjVal? "writtenOrder").isOk

private def converging : Scenario Unit := do
  together do
    add 1
    add 2
  double

#guard Id.run do
  let .ok [story] := { rulebook with scenarios := [("Converging", converging)] }.examples
    | return false
  let .arr #[group, later] := story.getObjValD "steps"
    | return false
  let .arr #[view] := group.getObjValD "views"
    | return false
  return !(group.getObjVal? "response").isOk
    && (view.getObjValD "after").getObjValD "count" == Lean.toJson 3
    && later.getObjValD "response" == Lean.toJson 6

def group : Step Action := { actions := [.add 1, .double], thorough := true }

def fresh : Possibility Model := { model := Model.fresh, names := [] }

def foreseen (order : List Nat) : String × String × String × Nat :=
  let (request, returned, announced, model) := rulebook.foresee fresh group order
  (request.compress, returned.compress, announced.compress, model.count)

-- What is handed back is listed in the order the actions were written,
-- whichever happened first. What is announced is in the order it happened.
#guard foreseen [0, 1]
  == (
    "{\"together\":{\"actions\":[{\"add\":{\"amount\":1}},\"double\"],\"thorough\":true}}",
    "[1,2]",
    "[\"added 1\",\"doubled\"]",
    2
  )
#guard foreseen [1, 0]
  == (
    "{\"together\":{\"actions\":[{\"add\":{\"amount\":1}},\"double\"],\"thorough\":true}}",
    "[1,0]",
    "[\"doubled\",\"added 1\"]",
    1
  )

#guard rulebook.describeStep group == "together: add 1 | double"
#guard rulebook.describeStep (.one (.add 3) true) == "add 3"

def answer (returned : String) (announced : String) (count : Nat) : Json :=
  Json.mkObj [(
    "performedTogether",
    Json.mkObj [
      ("returned", (Json.parse returned).toOption.getD Json.null),
      ("announced", (Json.parse announced).toOption.getD Json.null),
      (
        "sightings",
        Json.arr #[Json.mkObj [("observer", "the screen"), ("view", Json.mkObj [("count", count)])]]
      )
    ]
  )]

/-- Whether an answer is what the rules give for the group in this order. -/
def agrees (order : List Nat) (reply : Json) : Bool :=
  let (_, returned, announced, model) := rulebook.foresee fresh group order
  match checkAnswer [] returned announced [("the screen", toJson (screen.sees model))] reply
    "performedTogether" with
  | .ok (_, none) => true
  | _ => false

-- An answer fits the order it came from and not the other.
#guard agrees [0, 1] (answer "[1,2]" "[\"added 1\",\"doubled\"]" 2)
#guard ! agrees [1, 0] (answer "[1,2]" "[\"added 1\",\"doubled\"]" 2)
#guard agrees [1, 0] (answer "[1,0]" "[\"doubled\",\"added 1\"]" 1)
-- An answer no order gives: both acted as if they were first.
#guard ! agrees [0, 1] (answer "[1,0]" "[\"added 1\",\"doubled\"]" 1)
#guard ! agrees [1, 0] (answer "[1,0]" "[\"added 1\",\"doubled\"]" 1)

/-! ## Finding the orders the rules allow -/

/-- The counts the rules allow after the group, given what the SUT answered. -/
def ways (step : Step Action) (reply : Json) : Option (List Nat) :=
  match rulebook.waysTogether fresh step reply with
  | .ok found => some (found.map (·.model.count))
  | .error _ => none

#guard ways group (answer "[1,2]" "[\"added 1\",\"doubled\"]" 2) == some [2]
#guard ways group (answer "[1,0]" "[\"doubled\",\"added 1\"]" 1) == some [1]
-- Both acted as if they were first: no order gives that.
#guard ways group (answer "[1,0]" "[\"added 1\",\"doubled\"]" 1) == some []
-- Right results, wrong thing on the screen afterwards.
#guard ways group (answer "[1,2]" "[\"added 1\",\"doubled\"]" 3) == some []
-- One result missing is a wrong answer, not a disagreement.
#guard ways group (answer "[1]" "[\"added 1\",\"doubled\"]" 2) == none

def twenty : Step Action := {
  actions := (List.range 20).map fun place => .claim (place + 1)
  thorough := true
}

/-- What a SUT answers when the claim at `winner` came first of twenty. -/
def twentyAnswer (winner : Nat) : Json :=
  answer (Json.arr ((List.range 20).map fun _ => toJson (winner + 1)).toArray).compress
    s!"[\"claimed {winner + 1}\"]" (winner + 1)

-- Twenty at once: the answer says who came first, and that is all there is to find.
#guard ways twenty (twentyAnswer 7) == some [8]
#guard ways twenty (twentyAnswer 19) == some [20]
-- Two of the twenty each believing they came first.
#guard ways twenty
    (answer
      (Json.arr ((List.range 20).map fun place =>
        toJson (if place == 3 then 4 else 8)).toArray).compress
      "[\"claimed 8\",\"claimed 4\"]" 8)
  == some []

end ReglurTests.Together
