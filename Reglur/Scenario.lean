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

A scenario cannot look at the world directly, only through an observer. What
no observer sees is not behavior.
-/

namespace Reglur

namespace Scenario

/-- Where a scenario has got to. -/
structure Progress (World Action Returned Announced : Type) where
  world  : World
  /-- The actions carried out so far, oldest first. -/
  steps  : Array (Step Action) := #[]
  /-- What the latest action handed back and announced. -/
  latest : Option (Returned × List Announced) := none
  /-- Whether the actions carried out now skip the slow observers. -/
  quick  : Bool := false

/-- Why a scenario stopped early. -/
structure Failure where
  /-- How many actions had been carried out. -/
  afterSteps : Nat
  message    : String

end Scenario

/-- Something a scenario does, giving back an `α`. A whole scenario is a
`Scenario ... Unit`.

Each rulebook fixes the first four types once:

    abbrev Scenario := Reglur.Scenario World Action Returned Notice
-/
def Scenario (World Action Returned Announced : Type) (α : Type) : Type :=
  (World → Action → Outcome World Returned Announced) →
    Scenario.Progress World Action Returned Announced →
      Except Scenario.Failure (α × Scenario.Progress World Action Returned Announced)

namespace Scenario

variable {World Action Returned Announced : Type}

instance : Monad (Scenario World Action Returned Announced) where
  pure value := fun _ progress => .ok (value, progress)
  bind scenario next := fun perform progress =>
    match scenario perform progress with
    | .error failure => .error failure
    | .ok (value, progress) => next value perform progress

/-- Stop here: the scenario has gone wrong. -/
def fail {α : Type} (message : String) : Scenario World Action Returned Announced α :=
  fun _ progress => .error { afterSteps := progress.steps.size, message := message }

/-- What a step gives back to the scenario: what the action handed back, or
nothing at all. Lean picks from how the step is written.

    select 1                    -- a line on its own gives back nothing
    let result ← select 1       -- anywhere else, what the action handed back

A `do` block does not let a line on its own throw a value away, so without
this every step whose result is not wanted would need `let _ ←` in front. -/
class GivesBack (Returned : Type) (α : Type) where
  give : Returned → α

instance {Returned : Type} : GivesBack Returned Unit := ⟨fun _ => ()⟩

@[default_instance]
instance {Returned : Type} : GivesBack Returned Returned := ⟨id⟩

/-- Carry out one action, and give back what it handed back. -/
def act {α : Type} [GivesBack Returned α] (action : Action) :
    Scenario World Action Returned Announced α :=
  fun perform progress =>
    let outcome := perform progress.world action
    .ok (GivesBack.give outcome.returned, { progress with
      world := outcome.world,
      steps := progress.steps.push { action := action, thorough := !progress.quick },
      latest := some (outcome.returned, outcome.announced) })

/-- What the latest action handed back, for when the step itself was not asked. -/
def returned : Scenario World Action Returned Announced Returned :=
  fun _ progress =>
    match progress.latest with
    | some (returned, _) => .ok (returned, progress)
    | none => .error { afterSteps := 0, message := "nothing has been done yet, so nothing was handed back" }

/-- What the latest action announced. -/
def announced : Scenario World Action Returned Announced (List Announced) :=
  fun _ progress =>
    match progress.latest with
    | some (_, announced) => .ok (announced, progress)
    | none => .error { afterSteps := 0, message := "nothing has been done yet, so nothing was announced" }

/-- What an observer sees right now. -/
def see {View : Type} (observer : Observer World View) :
    Scenario World Action Returned Announced View :=
  fun _ progress => .ok (observer.sees progress.world, progress)

/-- Say what must hold here. The sugar for this and for `expectEqual` is `expect`. -/
def expectThat (condition : Prop) [Decidable condition]
    (otherwise : String := "what was expected does not hold") :
    Scenario World Action Returned Announced Unit :=
  if condition then pure () else fail otherwise

/-- Say what a value must be. When it is something else, the failure shows both. -/
def expectEqual {α : Type} [BEq α] [Repr α] (actual expected : α) :
    Scenario World Action Returned Announced Unit :=
  if actual == expected then pure ()
  else fail s!"expected {repr expected}\nbut the rules give {repr actual}"

/-- Stop here if something is wrong: `none` when all is well, or what is
wrong. `expect` is written in terms of this. -/
def verify (verdict : Option String) : Scenario World Action Returned Announced Unit :=
  match verdict with
  | none => pure ()
  | some message => fail message

/-- The answer to an expectation: nothing when it holds, or `what` when not. -/
def check (what : String) (holds : Bool) : Option String :=
  if holds then none else some what

/-- The answer to an expectation that two values are the same. When they are
not, it shows both. -/
def checkEqual {α : Type} [BEq α] [Repr α] (what : String) (actual expected : α) :
    Option String :=
  if actual == expected then none
  else some s!"{what}\n  expected:       {repr expected}\n  the rules give: {repr actual}"

/-- Do something without consulting the slow observers. For long setups. -/
def quickly {α : Type} (steps : Scenario World Action Returned Announced α) :
    Scenario World Action Returned Announced α :=
  fun perform progress =>
    match steps perform { progress with quick := true } with
    | .error failure => .error failure
    | .ok (value, after) => .ok (value, { after with quick := progress.quick })

/-- Do the same thing several times in a row. -/
def times {α : Type} (count : Nat) (steps : Scenario World Action Returned Announced α) :
    Scenario World Action Returned Announced Unit := do
  for _ in [0:count] do
    let _ ← steps

/-- Run a scenario against the rules, from a fresh world. Gives the actions it
carried out, or why it stopped. -/
def record (scenario : Scenario World Action Returned Announced Unit)
    (perform : World → Action → Outcome World Returned Announced) (start : World) :
    Except Failure (List (Step Action)) :=
  match scenario perform { world := start } with
  | .error failure => .error failure
  | .ok (_, progress) => .ok progress.steps.toList

/-- What is wrong with a scenario, if the rules do not meet its expectations. -/
def problem? (scenario : Scenario World Action Returned Announced Unit)
    (perform : World → Action → Outcome World Returned Announced) (start : World) :
    Option String :=
  match scenario.record perform start with
  | .ok _ => none
  | .error failure => some s!"after {failure.afterSteps} steps: {failure.message}"

end Scenario

end Reglur
