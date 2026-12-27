import Reglur.Outcome
import Reglur.Script
import Reglur.Observer

/-!
# Scenarios

A scenario describes one behavior: it carries out actions and says what is
expected along the way. It is written as a `do` block:

    def exactPrice : Scenario Unit := do
      restock (slot := 1) (count := 2)
      times 6 (insert .dime)
      let result ← select 1
      expectEqual result (.vended noCoins)
      expectEqual (← see display).credit 0

A scenario runs against the rules alone, with no system under test involved. That
checks every expectation, and leaves a script: the actions it carried out, in
order. The runner replays the script against the system under test (SUT).

So what a scenario reads back, from a step or with `returned`, `announced` and
`see`, is what the rules say. A scenario cannot react to what the SUT does.

A scenario cannot look at the model directly, only through an observer. What
no observer sees is not behavior.

## Steps taken together

    together do
      book (as := "Jane") (slot := nine)
      book (as := "Omar") (slot := nine)
    expect (← see calendar).bookings.length = 1

The steps inside `together` are sent to the SUT at the same moment. The rules
do not say which comes first, so from there on the scenario is checked once
for every model they could have left, whichever order they happened in, and
what it expects has to hold in each. That is why a scenario gives back a
list: one entry for each such model.
-/

namespace Reglur

namespace Scenario

/-- Where a scenario has got to. -/
structure Progress (Model Action Returned Announced : Type) where
  model : Model
  /-- The steps carried out so far, oldest first. -/
  steps : Array (Step Action) := #[]
  /-- What the latest action handed back and announced. -/
  latest : Option (Returned × List Announced) := none
  /-- Whether the actions carried out now skip the slow observers. -/
  quick : Bool := false
  /--
  Inside `together`: the actions gathered so far, which are not carried
  out until the block ends.
  -/
  gathering : Option (Array Action) := none
  /--
  Whether the latest step was several actions taken together, so that no
  one thing was handed back.
  -/
  blurred : Bool := false
  /--
  For each `together` so far, the order its actions are taken to have
  happened in here: `[2, 1]` is the second, then the first.
  -/
  orders : Array (List Nat) := #[]

/-- Why a scenario stopped early. -/
structure Failure where
  /-- How many steps had been carried out. -/
  afterSteps : Nat
  message : String

end Scenario

/--
Something a scenario does, giving back an `α`. A whole scenario is a
`Scenario ... Unit`.

It gives back a list because of `together`: one entry for each model the
steps taken together could have left. Without `together` the list has one
entry.

Each rulebook fixes the first four types once:

    abbrev Scenario := Reglur.Scenario Model Action Returned Notice
-/
def Scenario (Model Action Returned Announced : Type) (α : Type) : Type :=
  (Model → Action → Outcome Model Returned Announced)
    → Scenario.Progress Model Action Returned Announced
    → Except Scenario.Failure (List (α × Scenario.Progress Model Action Returned Announced))

namespace Scenario

structure Example (Model Action Returned Announced : Type) where
  title : String
  illustrates : List Lean.Name := []
  steps : Scenario Model Action Returned Announced Unit

variable {Model Action Returned Announced : Type}

instance : Monad (Scenario Model Action Returned Announced) where
  pure value := fun _ progress => .ok [(value, progress)]
  bind scenario next := fun perform progress => do
    let mut all := []
    for (value, progress) in ← scenario perform progress do
      all := all ++ (← next value perform progress)
    return all

/--
Which order the steps taken together are taken to have happened in, for a
failure's message. Nothing when there was no `together`.
-/
def Progress.inWhichOrder (progress : Progress Model Action Returned Announced) : String :=
  if progress.orders.isEmpty then
    ""
  else
    let each := progress.orders.toList.map fun order => ", ".intercalate (order.map toString)
    s!"\n  when the steps taken together happen in the order {"; then ".intercalate each}"

/-- Stop here: the scenario has gone wrong. -/
def fail {α : Type} (message : String)
    : Scenario Model Action Returned Announced α := fun _ progress =>
  .error { afterSteps := progress.steps.size, message := message ++ progress.inWhichOrder }

/--
What a step gives back to the scenario: what the action handed back, or
nothing at all. Lean picks from how the step is written.

    select 1                    -- a line on its own gives back nothing
    let result ← select 1       -- anywhere else, what the action handed back

A `do` block does not let a line on its own throw a value away, so without
this every step whose result is not wanted would need `let _ ←` in front.
-/
class GivesBack (Returned : Type) (α : Type) where
  give : Returned → α
  /--
  What to give back when the action has not been carried out yet, as
  inside `together`. Only "nothing" can be given then.
  -/
  unasked : Option α

instance {Returned : Type} : GivesBack Returned Unit := ⟨fun _ => (), some ()⟩

@[default_instance]
instance {Returned : Type} : GivesBack Returned Returned := ⟨id, none⟩

/--
Carry out one action, and give back what it handed back. Inside
`together` the action is only noted, to be carried out with the others.
-/
def act {α : Type} [GivesBack Returned α] (action : Action) (isFixture := false)
    : Scenario Model Action Returned Announced α := fun perform progress =>
  match progress.gathering with
  | some gathered =>
    if isFixture then
      .error ⟨progress.steps.size, "run fixtures separately, outside `together`"⟩
    else
      match @GivesBack.unasked Returned α _ with
      | some nothing => .ok [(nothing, { progress with gathering := some (gathered.push action) })]
      | none =>
        .error {
          afterSteps := progress.steps.size
          message :=
            "inside `together` a step cannot be asked what it handed back: \
              that depends on which step came first"
        }
  | none =>
    let outcome := perform progress.model action
    .ok [(
      GivesBack.give outcome.returned,
      {
        progress with
        model := outcome.model
        steps := progress.steps.push (.one action (!progress.quick))
        latest := some (outcome.returned, outcome.announced)
        blurred := false
      }
    )]

/--
Every model that several actions can leave, whichever order they happen
in, each with one order that leaves it. Gives `none` when there are more ways
to go than `budget` allows looking at.

Orders that reach the same model with the same actions still to come are
followed once, so the work grows with how many different models there are on
the way, not with how many orders. Twenty customers after one slot is twenty
models. Twenty customers after twenty different slots is a million, because
any of them may have got in first.
-/
def modelsAfter
    [BEq Model]
    (perform : Model → Action → Outcome Model Returned Announced) (start : Model)
    (actions : List Action)
    (budget : Nat := 3000)
    : Option (List (Model × List Nat)) := Id.run do
  -- Each entry: a model, the places of the actions still to come, and the
  -- places already taken, latest first.
  let mut todo : List (Model × List Nat × List Nat) := [(start, List.range actions.length, [])]
  let mut seen : Array (Model × List Nat) := #[]
  let mut left : Array (Model × List Nat) := #[]
  let mut looked := 0
  while true do
    match todo with
    | [] => return some left.toList
    | (model, remaining, taken) :: rest =>
      todo := rest
      if seen.any fun (other, others) => others == remaining && other == model then continue
      seen := seen.push (model, remaining)
      looked := looked + 1
      if looked > budget then return none
      let next :=
        remaining.filterMap fun place =>
          actions[place]?.map fun action => (place, (perform model action).model)
      if next.all fun (_, after) => after == model then
        -- Nothing still to come changes anything, so this model is what is left.
        if ! left.any fun (other, _) => other == model then
          left := left.push (model, taken.reverse ++ remaining)
        continue
      for (place, after) in next do
        todo := (after, remaining.erase place, place :: taken) :: todo
  return none

/--
Take several steps at the same moment. The SUT is sent all of them at
once, and may carry them out in any order. Whatever the scenario expects
afterwards has to hold whichever order that was.

    together do
      book (as := "Jane") (slot := nine)
      book (as := "Omar") (slot := nine)

Inside, steps are written on lines of their own.
-/
def together [BEq Model] (steps : Scenario Model Action Returned Announced Unit)
    : Scenario Model Action Returned Announced Unit := fun perform progress =>
  let stop (message : String)
      : Except Failure (List (Unit × Progress Model Action Returned Announced)) :=
    .error { afterSteps := progress.steps.size, message := message }
  if progress.gathering.isSome then
    stop "`together` cannot be used inside `together`"
  else
    match steps perform { progress with gathering := some #[] } with
    | .error failure => .error failure
    | .ok [((), gathered)] =>
      let actions := (gathered.gathering.getD #[]).toList
      if actions.length < 2 then
        stop "`together` needs at least two steps"
      else
        match modelsAfter perform progress.model actions with
        | none =>
          stop "the steps taken together can leave more different models on the way than can \
            be looked at: take fewer together, or steps that get in each other's way"
        | some left =>
          .ok (left.map fun (model, order) => (
            (),
            {
              progress with
              model := model
              steps := progress.steps.push { actions := actions, thorough := !progress.quick }
              latest := none
              blurred := true
              orders := progress.orders.push (order.map (· + 1))
            }
          ))
    | .ok _ => stop "`together` cannot be used inside `together`"

/-- Why there is nothing to read back from the latest step. -/
def nothingToRead (progress : Progress Model Action Returned Announced) (what : String)
    : Failure := {
  afterSteps := progress.steps.size
  message :=
    if progress.blurred then
      s!"the latest steps were taken together, so no one thing was {what}"
    else
      s!"nothing has been done yet, so nothing was {what}"
}

/-- What the latest action handed back, for when the step itself was not asked. -/
def returned : Scenario Model Action Returned Announced Returned := fun _ progress =>
  match progress.latest with
  | some (returned, _) => .ok [(returned, progress)]
  | none => .error (nothingToRead progress "handed back")

/-- What the latest action announced. -/
def announced : Scenario Model Action Returned Announced (List Announced) := fun _ progress =>
  match progress.latest with
  | some (_, announced) => .ok [(announced, progress)]
  | none => .error (nothingToRead progress "announced")

/-- What an observer sees right now. -/
def see {View : Type} (observer : Observer Model View)
    : Scenario Model Action Returned Announced View := fun _ progress =>
  .ok [(observer.sees progress.model, progress)]

/-- Say what must hold here. The sugar for this and for `expectEqual` is `expect`. -/
def expectThat
    (condition : Prop) [Decidable condition]
    (otherwise : String := "what was expected does not hold")
    : Scenario Model Action Returned Announced Unit :=
  if condition then pure () else fail otherwise

/-- Say what a value must be. When it is something else, the failure shows both. -/
def expectEqual {α : Type} [BEq α] [Repr α] (actual expected : α)
    : Scenario Model Action Returned Announced Unit :=
  if actual == expected then
    pure ()
  else
    fail s!"expected {repr expected}\
      \nbut the rules give {repr actual}"

/--
Stop here if something is wrong: `none` when all is well, or what is
wrong. `expect` is written in terms of this.
-/
def verify (verdict : Option String) : Scenario Model Action Returned Announced Unit :=
  match verdict with
  | none => pure ()
  | some message => fail message

/-- The answer to an expectation: nothing when it holds, or `what` when not. -/
def check (what : String) (holds : Bool) : Option String := if holds then none else some what

/--
The answer to an expectation that two values are the same. When they are
not, it shows both.
-/
def checkEqual
    {α : Type} [Repr α] (what : String) (actual expected : α) [Decidable (actual = expected)]
    : Option String :=
  if actual = expected then
    none
  else
    some s!"{what}\
      \n  expected:       {repr expected}\
      \n  the rules give: {repr actual}"

/-- Do something without consulting the slow observers. For long setups. -/
def quickly {α : Type} (steps : Scenario Model Action Returned Announced α)
    : Scenario Model Action Returned Announced α := fun perform progress =>
  match steps perform { progress with quick := true } with
  | .error failure => .error failure
  | .ok results =>
    .ok (results.map fun (value, after) => (value, { after with quick := progress.quick }))

/-- Do the same thing several times in a row. -/
def times {α : Type} (count : Nat) (steps : Scenario Model Action Returned Announced α)
    : Scenario Model Action Returned Announced Unit := do
  for _ in [0:count] do
    let _ ← steps

/--
Run a scenario against the rules, from a fresh model. Gives the steps it
carried out, or why it stopped.

After `together` the scenario has been run once for every model. Each of
those must have carried out the same steps, or there would be no one script
to replay.
-/
def record
    [BEq Action]
    (scenario : Scenario Model Action Returned Announced Unit)
    (perform : Model → Action → Outcome Model Returned Announced) (start : Model)
    : Except Failure (List (Step Action)) :=
  match scenario perform { model := start } with
  | .error failure => .error failure
  | .ok [] => .ok []
  | .ok ((_, first) :: others) =>
    if others.all fun (_, other) => other.steps == first.steps then
      .ok first.steps.toList
    else
      .error {
        afterSteps := first.steps.size
        message :=
          "what this scenario does after `together` depends on which step \
            came first, so there is no one list of steps to replay"
      }

/-- What is wrong with a scenario, if the rules do not meet its expectations. -/
def problem?
    [BEq Action]
    (scenario : Scenario Model Action Returned Announced Unit)
    (perform : Model → Action → Outcome Model Returned Announced) (start : Model)
    : Option String :=
  match scenario.record perform start with
  | .ok _ => none
  | .error failure => some s!"after {failure.afterSteps} steps: {failure.message}"

end Scenario

end Reglur
