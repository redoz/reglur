import Reglur.Outcome
import Reglur.Gen
import Reglur.Family
import Reglur.Scenario
import Reglur.Seen
import Reglur.Chapters
import Reglur.Process
import Reglur.StepKind
import Reglur.UseCase

/-!
# A rulebook

The one declaration that ties a rulebook together and hands it to the tool.
-/

namespace Reglur

/-- A business role, optionally bound to a named participant in an example. -/
structure Participant where
  role : String
  name : Option String := none
deriving DecidableEq, Repr, Lean.ToJson

def Actor.participant (actor : Actor) (name : Option String := none) : Participant :=
  ⟨actor.role, name⟩

structure Notification where
  recipient : Participant
  message : String
deriving DecidableEq, Repr, Lean.ToJson

/--
Project the same actions and announcements used in replay onto business
participants. An event such as time passing has no requester.
-/
structure Participants (Action Announced : Type) where
  system : String
  requester : Action → Option Participant
  notification : Announced → Notification

def Participants.notifications (people : Participants Action Announced) (notices : List Announced)
    : List Notification :=
  notices.map people.notification

/--
The declaration shown in a source window. Paths are relative to the Lean
source root. Both line numbers are one-based and inclusive.
-/
structure SourceLocation where
  declaration : Lean.Name
  file : String
  firstLine : Nat
  lastLine : Nat

/-- A named behaviour to look for on a model transition. -/
structure ReachGoal (Model Action Returned Announced : Type) where
  title : String
  reached : Model → Action → Outcome Model Returned Announced → Bool

def ReachGoal.response (title : String) (input : A → Option I) (accept : I → R → Bool)
    : ReachGoal M A R N where
  title
  reached _ action out := (input action).any (accept · out.returned)

/--
A rulebook describes how a system should behave, apart from the code that
implements it. The real system is the system under test, or SUT. The author supplies four types:

* `Model`: the rules' own record of what the SUT should be remembering.
* `Action`: everything that can be done to it.
* `Returned`: what an action hands back.
* `Announced`: what an action announces.
-/
structure Rulebook (Model Action Returned Announced : Type) where
  /-- Shown in reports, and used to name the files the tool writes. -/
  name : String
  /-- Organisation only. Chapters do not select or order executable laws. -/
  chapters : List Chapter := []
  /--
  The model every scenario starts from. Each scenario has its own, and
  nothing of it is shared.
  -/
  start : Model
  /-- What each action does. -/
  perform : Model → Action → Outcome Model Returned Announced
  /-- A single classification for replay, laws, exploration and publication. -/
  stepKind : Action → StepKind := fun _ => .action
  /-- Original declaration, independent of the title or handler. -/
  stepSource : Action → Option Lean.Name := fun _ => none
  /-- Who can see what, from outside. -/
  observers : List (AnyObserver Model) := []
  /-- The scenarios, each with its name. -/
  scenarios : List (String × Scenario Model Action Returned Announced Unit) := []
  families : List (Family (Scenario Model Action Returned Announced Unit)) := []
  /-- When supplied, search for these behaviours in place of vocabulary shapes. -/
  goals : List (ReachGoal Model Action Returned Announced) := []
  /--
  How to pick the next action of a random scenario, given the model so
  far. Without it there are no random scenarios.
  -/
  pickAction : Option (Model → Gen Action) := none
  /-- How many random scenarios to make. -/
  randomScenarios : Nat := 0
  /-- A random scenario has at least this many steps. -/
  shortest : Nat := 5
  /-- A random scenario has fewer than this many steps. -/
  longest : Nat := 35
  /--
  How an action reads in a report, such as "restock slot 1 with 2 items".
  An action without a title is shown as the JSON that is sent to the driver.
  -/
  title : Action → Option String := fun _ => none
  /--
  Laws stated over what can be seen from outside, to hold the SUT itself
  to. See `Seen.lean`.
  -/
  laws : List Law := []
  /--
  The rulebook's vocabulary as JSON, for the tools that write drivers: its
  actions, what they hand back and announce, and what each observer sees.
  `declare_rulebook` fills this in.
  -/
  vocabulary : Option String := none
  /-- Reader-facing metadata captured while the Lean environment is available. -/
  catalog : String := "[]"
  participants : Option (Participants Action Announced) := none
  useCases : List UseCase := []
  processes : List (Process Model Action Returned) := []
  /-- Bounds the printed and interactive explorations, not the flows. -/
  processDepth : Nat := 4
  /-- Total number of choices across the published process trees. -/
  processBudget : Nat := 10000
  /-- Presentation only. Keys are qualified entity projections. -/
  fieldFormats : List (Lean.Name × (Nat → String)) := []
  /-- Entity and relationship descriptions to display beside the diagram. -/
  diagramNotes : List Lean.Name := []
  /-- Link a source file to a web viewer. Return `none` to keep the path plain. -/
  sourceLink : SourceLocation → Option String := fun _ => none
  tags : List (Lean.Name × List String) := []
  decodeAction : Option (Lean.Json → Except String Action) := none

variable {Model Action Returned Announced : Type}

def Rulebook.validateGoals (book : Rulebook Model Action Returned Announced)
    : Except String Unit := do
  let titles := book.goals.map (·.title)
  if titles.any (·.trimAscii.isEmpty) || titles.eraseDups != titles then
    throw "search goals need distinct, nonblank titles"

def Rulebook.isFixture (book : Rulebook Model Action Returned Announced) (step : Action) : Bool :=
  book.stepKind step == .fixture

def Rulebook.validatePosition
    [BEq Action]
    (book : Rulebook Model Action Returned Announced) (context : String)
    (position : Flow.Position Model Action Returned)
    : Except String (Flow.Position Model Action Returned) := do
  if !position.canEnd && position.choices.isEmpty then
    throw s!"{context}: no action can complete this flow"
  let mut actions := []
  for choice in position.choices do
    if book.isFixture choice.action then
      throw s!"{context}: {choice.label}: setup is not a process choice"
    if actions.contains choice.action then
      throw s!"{context}: {choice.label}: repeated action at the same fork"
    actions := choice.action :: actions
  return position

def Rulebook.processPosition
    [BEq Action]
    (book : Rulebook Model Action Returned Announced) (context : String) (model : Model)
    (flow : Flow Model Action Returned) :=
  book.validatePosition context (flow.position model)

/-- Does this sequence form a complete path? A matching prefix need not be complete. -/
def Rulebook.accepts
    [BEq Action]
    (book : Rulebook Model Action Returned Announced) (process : Process Model Action Returned)
    (actions : List Action)
    : Except String Bool := do
  let mut model := book.start
  let mut position ← book.processPosition process.title model process.flow
  for action in actions do
    let some choice := position.choices.find? (·.action == action)
      | return false
    let out := book.perform model action
    model := out.model
    position ← book.processPosition process.title model (choice.next out.returned)
  return position.canEnd

def Rulebook.ownerOf (book : Rulebook Model Action Returned Announced) (decl : Lean.Name)
    : Option Lean.Name :=
  Chapter.ownerOf book.chapters decl

def Rulebook.randomActions
    (book : Rulebook Model Action Returned Announced) (pick : Model → Gen Action)
    : Nat → Model → Gen (List Action)
  | 0, _ => return []
  | count + 1, model => do
    let action ← pick model
    let rest ← randomActions book pick count (book.perform model action).model
    return action :: rest

def Rulebook.randomScript
    (book : Rulebook Model Action Returned Announced) (pick : Model → Gen Action) (seed : Nat)
    : Script Action :=
  let actions :=
    Gen.run (seed := seed) do
      let extra ← Gen.below (max 1 (book.longest - book.shortest))
      randomActions book pick (book.shortest + extra) book.start
  { name := s!"random {seed}", steps := actions.map fun action => .one action true }

variable [BEq Action]

def Rulebook.recordScenario
    (book : Rulebook Model Action Returned Announced) (name : String)
    (scenario : Scenario Model Action Returned Announced Unit)
    : Except Scenario.Failure (Script Action) := do
  let steps ← scenario.record book.perform book.start
  for step in steps, index in [:steps.length] do
    if step.isTogether && step.actions.any book.isFixture then
      throw { afterSteps := index, message := "run fixtures separately, outside `together`" }
  return { name, steps }

/-- Each scenario run against the rules: its script, or why it stopped. -/
def Rulebook.recorded (book : Rulebook Model Action Returned Announced)
    : List (String × Except Scenario.Failure (Script Action)) :=
  book.scenarios.map fun (name, scenario) => (name, book.recordScenario name scenario)

/-- One entry for each scenario whose expectations the rules do not meet. -/
def Rulebook.problems (book : Rulebook Model Action Returned Announced) : List String :=
  book.recorded.filterMap fun (name, result) =>
    match result with
    | .ok _ => none
    | .error failure =>
      some s!"scenario \"{name}\", after {failure.afterSteps} steps:\
        \n{failure.message}"

/--
Everything to replay against the SUT: the scripts the scenarios
left, then the random ones.
-/
def Rulebook.scripts (book : Rulebook Model Action Returned Announced) : List (Script Action) :=
  let written := book.recorded.filterMap fun (_, result) => result.toOption
  match book.pickAction with
  | none => written
  | some pick => written ++ (List.range book.randomScenarios).map (book.randomScript pick)

/--
A short name for the rulebook's vocabulary, which changes whenever the
vocabulary does. A driver built from an older vocabulary carries an older one.
-/
def Rulebook.fingerprint (book : Rulebook Model Action Returned Announced) : Option String := do
  let vocabulary ← (Lean.Json.parse (← book.vocabulary)).toOption
  (vocabulary.getObjValAs? String "fingerprint").toOption

/--
Fail unless the rules meet every scenario's expectations. Put
`#eval rulebook.check` after a rulebook to have the build do this.
-/
def Rulebook.check (book : Rulebook Model Action Returned Announced) : IO Unit := do
  IO.ofExcept (Family.validateSelection book.families (book.families.map (·.name.toString)) [])
  IO.ofExcept book.validateGoals
  unless book.useCases.isEmpty do
    let catalog ← IO.ofExcept (Lean.Json.parse book.catalog >>= Lean.Json.getArr?)
    discard <| IO.ofExcept (UseCase.resolve book.useCases catalog)
  match book.problems with
  | [] => pure ()
  | problems => throw (IO.userError ("\n\n".intercalate problems))

end Reglur
