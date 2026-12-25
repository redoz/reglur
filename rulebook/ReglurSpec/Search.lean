import ReglurSpec.Behaviour
import Courses

namespace ReglurSpec.Exploration
open Reglur

structure SeededDraw where
  state : Nat
  exclusiveLimit : Nat

@[rule "The generator must start a reproducible stream from the scenario's zero-based seed."]
def initialise (seed state : Nat) : Prop := state = ((seed + 1) * 11400714819323198485) % (2 ^ 64)

/--
A picker has type Model → Reglur.Gen Action. Gen α is StateM Rng α. Rng has a Nat field state. Gen.run (gen : Gen α) (seed : Nat) starts from Rng.seeded seed. It returns the generated value and discards the final state. To obtain both, use StateT.run gen r.

Rng.below (r : Rng) (n : Nat) returns the number and next Rng. Gen.below (n : Nat) performs the same draw in the current stream. If n = 0, return all 32 high bits. In Lean, the remainder modulo zero is the dividend. If n = 1, return zero. Both cases advance the state once.
-/
@[rule "Each draw must advance the state once. The result must equal the high 32 bits of the new state modulo the requested limit."]
def draw (input : SeededDraw) (result : Nat × Nat) : Prop :=
  result.2 = (input.state * 6364136223846793005 + 1442695040888963407) % (2 ^ 64)
    ∧ result.1 = (result.2 / (2 ^ 32)) % input.exclusiveLimit

instance (input : SeededDraw) (result : Nat × Nat) : Decidable (draw input result) := by
  unfold draw; infer_instance

@[evidence "The seed determines the initial generator state."]
theorem seeded (seed : Nat) : initialise seed (Rng.seeded seed).state := by rfl

@[evidence "Every draw gives the specified value and next state."]
theorem generated (state limit : Nat)
    : draw ⟨state, limit⟩ ((Rng.below ⟨state⟩ limit).1, (Rng.below ⟨state⟩ limit).2.state) := by
  constructor <;> rfl

structure ChanceDraw where
  state : Nat
  percent : Nat

/--
Even for zero or a percentage of 100 or more, Gen.chance (percent : Nat) consumes one draw below 100.
-/
@[rule "The percentage test must succeed if and only if the draw is below the percentage."]
def chance (input : ChanceDraw) (result : Bool × Nat) : Prop :=
  let roll := result.2 / (2 ^ 32) % 100
  draw ⟨input.state, 100⟩ (roll, result.2) ∧ result.1 = decide (roll < input.percent)

@[evidence "Even when the answer is certain, the percentage test advances the state exactly once."]
theorem percentage (input : ChanceDraw)
    : chance input
      (let (value, next) := StateT.run (Gen.chance input.percent) ⟨input.state⟩
       (value, next.state)) := by
  exact ⟨⟨rfl, rfl⟩, rfl⟩

structure ChoiceDraw where
  state : Nat
  weights : List Nat

/--
Gen.oneOf (choices : List α) assigns weight one to each position, including repetitions. Gen.weighted (choices : List (Nat × Gen α)) uses the supplied weights. Count positions from zero. A position with zero weight cannot win.

The result here gives the selected position and the stream state immediately after selection. For oneOf, return the value at that position. For weighted, run only the selected generator from that state. Keep its final state.
-/
@[rule "The generator must select the first position whose cumulative weight exceeds the draw. If the total weight is zero, no position qualifies."]
def selectedPosition (input : ChoiceDraw) (result : Option Nat × Nat) : Prop :=
  let total := input.weights.sum
  let roll := result.2 / (2 ^ 32) % total
  draw ⟨input.state, total⟩ (roll, result.2)
    ∧ result.1
      = (List.range input.weights.length).find? fun i => roll < (input.weights.take (i + 1)).sum

structure EmptyChoice where
  state : Nat
  fallback : Nat

/--
Even for a nonempty list, both oneOf and weighted require [Inhabited α]. Use the instance at the call
site. The numbers here represent the supplied default and the returned value.

An empty list and a list of only zero weights are both valid. Neither case causes a panic, a retry or a
skipped action. The generator never evaluates a branch with zero weight. If the selected generator
itself picks from an empty list, it consumes a second draw. If the picker is never called, as in a
zero-step script, it consumes no draws.
-/
@[rule "If no choice qualifies, the generator must consume one draw. It must return the result type's default. It must not run a branch."]
def emptyChoice (input : EmptyChoice) (result : Nat × Nat) : Prop :=
  result.1 = input.fallback ∧ draw ⟨input.state, 0⟩ (result.2 / (2 ^ 32), result.2)

private def sampled (gen : Gen Nat) (state : Nat) : Nat × Nat :=
  let (value, next) := StateT.run gen ⟨state⟩
  (value, next.state)

@[evidence "From any starting state, both generators return the supplied default for an empty list and advance once."]
theorem emptyLists (input : EmptyChoice)
    : letI : Inhabited Nat := ⟨input.fallback⟩
      emptyChoice input (sampled (Gen.oneOf []) input.state)
        ∧ emptyChoice input (sampled (Gen.weighted []) input.state) := by
  constructor <;> exact ⟨rfl, rfl, (Nat.mod_zero _).symm⟩

structure Generation where
  shortest : Nat
  longest : Nat
  seed : Nat

/--
Without pickAction, Reglur generates no random scripts. The default value of randomScenarios is zero. For random scripts, use seeds 0 through randomScenarios − 1. Use the titles “random 0”, “random 1”, and so on.

Even for a fixed length, consume the length draw. Continue the same stream to pick an action from the fresh model. Apply the expected outcome. Pick the next action from the resulting model. Record each action as a separate thorough step.
-/
@[rule "By default, random scripts have 5 through 34 steps. If longest exceeds shortest, the range must include shortest and exclude longest. Otherwise, the length must equal shortest."]
def length (settings : Generation) (steps : Nat) : Prop :=
  ∃ initial result,
    initialise settings.seed initial
      ∧ draw ⟨initial, max 1 (settings.longest - settings.shortest)⟩ result
      ∧ steps = settings.shortest + result.1

@[evidence "For a fixed or reversed range, the length always equals shortest."]
theorem fixedLength (settings : Generation) (fixed : settings.longest ≤ settings.shortest)
    : length settings settings.shortest := by
  let state := Rng.seeded settings.seed
  let limit := max 1 (settings.longest - settings.shortest)
  let result := state.below limit
  refine ⟨state.state, (result.1, result.2.state), seeded _, generated _ _, ?_⟩
  have one : limit = 1 := by unfold limit; omega
  simp [result, one, Rng.below, Nat.mod_one]

structure Transition where
  setup : Bool
  action : String
  reply : String
  before : List Nat
  after : List Nat

structure Goal where
  title : String
  reached : Transition → Bool

/--
By default, search for values described by the vocabulary. An author may
instead list goals for the behaviour of this system. Use distinct, nonblank
titles. A goal can select a particular action and reply, or relate an input
and its outcome to the state before the step. The initial state alone earns
no such goal.

Use the same goals when crediting a baseline, searching the model and
suggesting scripts to a driver. Reaching a goal in the model says nothing
about whether the system under test has reached it.
-/
@[rule "For declared goals, count exactly those satisfied by the model transition of a business step, in declaration order."]
def reachedGoals (input : List Goal × Transition) (reached : List String) : Prop :=
  reached = if input.2.setup then [] else (input.1.filter (·.reached input.2)).map (·.title)

private def refused := fun (step : Transition) =>
  step.action == "release" && step.reply == "refused"

private def goals : List Goal := [
  ⟨"Release refused", refused⟩,
  ⟨
    "Refusal retains the slot",
    fun step => refused step && !step.before.isEmpty && step.before == step.after
  ⟩
]

private def release : Transition := ⟨false, "release", "refused", [1], [1]⟩

#guard (rules_for% [reachedGoals]).permits (goals, release)
  ["Release refused", "Refusal retains the slot"]
#guard (rules_for% [reachedGoals]).permits (goals, { release with after := [] }) ["Release refused"]
#guard (rules_for% [reachedGoals]).permits (goals, { release with action := "acquire" }) []
#guard (rules_for% [reachedGoals]).permits (goals, { release with setup := true }) []

structure Targets where
  possible : List String
  initial : List String
  written : List String
  everything : Bool

/--
reach [--everything] [--models N] [--draws N] requires a vocabulary and a picker. If either is absent, return 2 before searching or starting a driver. This also applies with --with.

Enumerate Boolean values, empty and nonempty lists, absent and present options and every choice case. Visit the fields and items of each value. At recursive references, stop descending. Do not enumerate numbers or text.

For baseline coverage, replay each group in written order. Count each action's intermediate observations. Fixtures advance the model but earn no targets. Use written scripts by default. Count generated scripts only for explicitly selected seeds. With --everything, omit the baseline and reject case selectors.
-/
@[rule "The search must exclude targets reached initially. Unless --everything is set, it must also exclude targets reached by the selected baseline."]
def wanted (targets : Targets) (remaining : List String) : Prop :=
  remaining
    = targets.possible.filter fun t =>
      ! targets.initial.contains t && (targets.everything || ! targets.written.contains t)

-- Only setup reports payment. Without its effect the invitation would fail.
#guard Id.run do
  let scripts := Courses.rulebook.scripts.filter (·.name == "Invite the same learner again")
  let reached := Courses.rulebook.reachedByScripts scripts
  return reached.contains "handed back: invited" && ! reached.contains "handed back: paid"

/--
Use these sources in order: “handed back”, “announced” and the observer display names. An announcement target describes one announcement rather than the entire list. For Booleans, use true then false. For options, use missing then there. For lists, use empty then not empty.

Visit child fields in declaration order. Separate fields and choice cases with a dot. Before visiting list items, append [] to the list path. Options add no path component.
-/
@[rule "A target name must give its source, path and value. At the root, the name must omit the path and ‘is’."]
def targetName (parts : String × String × String) (label : String) : Prop :=
  let (who, path, value) := parts
  label = who ++ ": " ++ (if path.isEmpty then "" else path ++ " is ") ++ value

structure TargetVisit where
  remaining : List String
  encountered : List String

/--
Enumeration determines the order of possible targets and the order of missing targets in the report. Discovery follows the values that the model produces. Visit the expected response first. Then visit each announcement in order. Finally, visit the resulting views.

Visit each case or container before its contents. Visit fields in declaration order. Visit list items from first to last. An absent option and an empty list have no children. Keep only the first occurrence of each outstanding target.

For example, a print ticket lists whether each page is in colour. With [false, true, false], the search discovers “not empty”, then false, then true. Enumeration lists true before false, but the bullets preserve discovery order.
-/
@[rule "Even if the vocabulary uses a different order, Reglur must list new targets in discovery order."]
def discoveryOrder (visit : TargetVisit) (labels : List String) : Prop :=
  labels = (visit.encountered.filter (visit.remaining.contains ·)).eraseDups

#guard (rules_for% [discoveryOrder]).permits
  ⟨["empty", "not empty", "true", "false"], ["queued", "not empty", "false", "true", "false"]⟩
  ["not empty", "false", "true"]

#guard [
    ("handed back", "", "added"), ("handed back", "added.groupRate", "true"),
    ("orders", "seats[].invitation", "missing")
  ].all fun parts =>
  let label := Reach.label parts.1 parts.2.1 parts.2.2
  letI : Decidable (targetName parts label) := by unfold targetName; infer_instance
  decide (targetName parts label) && Courses.rulebook.everythingToReach.contains label

structure Visit where
  modelIndex : Nat
  draws : Nat

/--
Visit distinct models in breadth-first order. The default limit is 5000 models. Number visits from zero. For each seed, run the picker on the visited model without a length draw. Keep the first occurrence of each action in draw order. If the immediate successor is new, add only that successor to the queue.

On visits 0 through 49, repeat each action before trying the next. Limit each action to 60 executions in total. Check the expected response, each announcement and the resulting views. If the model did not change, stop repeating the action.

When the search finds all targets, stop searching. Print suggested Lean scenarios. An unsuccessful search returns 0. It does not prove that the missing targets are impossible to reach.
-/
@[rule "By default, the search samples 40 actions per model. It must assign consecutive seeds in visit order."]
def samples (visit : Visit) (seeds : List Nat) : Prop :=
  seeds = (List.range visit.draws).map (visit.modelIndex * visit.draws + ·)

/--
The first random draw sets the script length to three. The team adds one
seat and three more, then submits the order. Search uses the first draw for
the action itself. Repeating that one-seat request fills the order after
twenty requests. The next request receives `full`. The first path found
need not be the shortest.
-/
@[rule "For course orders, seed 0 must produce three random steps. Search must first receive `full` on the twenty-first one-seat request."]
def signal (randomZero firstPath : List Courses.Action) : Prop :=
  randomZero = [.add 1, .add 3, .submit 1] ∧ firstPath = List.replicate 21 (.add 1)

#guard Id.run do
  let generated := Courses.rulebook.randomScript Courses.chooseStep 0
  let ([(_, path)], 1) := Courses.rulebook.search Courses.chooseStep ["handed back: full"] 1 1
    | return false
  return (rules_for% [signal]).permits (generated.steps.flatMap (·.actions)) path

structure SearchReport where
  book : String
  total : Nat
  everything : Bool
  visits : Nat
  found : Nat
  missing : List (String × Option String)

/--
For model search, count targets rather than distinct paths. In both modes, the initial count includes initial observations. Keep missing targets in vocabulary order. For each missing target, name only the first random script that reaches it. A random discovery does not change any count. Omit empty sections. End each line, including the last, with a newline.
-/
@[rule "The search report must show coverage and model visits before missing targets and suggested scenarios."]
def searchReport (r : SearchReport) (lines : List String) : Prop :=
  let known := r.total - r.found - r.missing.length
  let heading := if r.everything then "there from the start" else "reached by the written scenarios"
  let missing :=
    if r.missing.isEmpty then
      []
    else
      ["", "Not found. Either the rules cannot do it, or the search did not go far enough:"]
        ++ r.missing.map fun (target, hit) =>
          "  " ++ target
            ++ (hit.map fun title => s!"   (the scenario \"{title}\" reaches it)").getD ""
  lines
    = [
        s!"rulebook \"{r.book}\": {r.total} things to reach", s!"  {known} {heading}",
        s!"  {r.found} more found by searching {r.visits} models",
        s!"  {r.missing.length} not found"
      ]
      ++ missing ++ (if r.found = 0 then [] else ["", "Scenarios for what was found:"])

/--
Each discovery pairs its label with the first complete action list that reached the target. Here a number identifies each distinct action list. Lists are equal if their actions and inputs are equal. The spelling of the printed steps does not affect equality. Keep paths and labels in order of first discovery.
-/
@[rule "Reglur must suggest one scenario per distinct path. Each suggestion must list every new target that the path reaches."]
def suggestionGroups (found : List (String × Nat)) (groups : List (Nat × List String)) : Prop :=
  groups
    = (found.map Prod.snd).eraseDups.map fun path =>
      (path, found.filterMap fun (label, witness) => if witness = path then some label else none)

structure SuggestedCall where
  action : String
  inputs : List (String × String)

def argument (value : String) : String :=
  if (value.contains ' ' || value.startsWith "-")
      && ! ["[", "{", "\""].any (value.startsWith ·) then
    "(" ++ value ++ ")"
  else
    value

/--
Use the Lean action name and input order from the vocabulary. Include defaults. Write numbers and Booleans as literals. Write strings with escapes. For handles, use the index. For own names, use the original text.

Write lists as [a, b]. Write options as none or as some followed by one argument. Write records as { field := value, other := value }. Write choices as .tag followed by positional arguments in field order.

For lists, records and quoted strings, omit parentheses. For other positional arguments, use parentheses if the argument starts with a minus sign or contains a space. Named inputs already delimit their values.
-/
@[rule "For one input, the suggestion must use a positional argument. For multiple inputs, it must name each input."]
def suggestedCall (step : SuggestedCall) (line : String) : Prop :=
  line
    = match step.inputs with
      | [] => step.action
      | [(_, value)] => step.action ++ " " ++ argument value
      | inputs =>
        step.action ++ String.join (inputs.map fun (key, value) => s!" ({key} := {value})")

structure Suggestion where
  targets : List String
  steps : List String
  response : String

def foldedSteps (steps : List String) : List String :=
  let runs :=
    steps.foldr
      (fun step (rest : List (String × Nat)) =>
        match rest with
        | (next, count) :: tail =>
          if step = next then (step, count + 1) :: tail else (step, 1) :: rest
        | [] => [(step, 1)])
      []
  runs.map fun (step, count) => if count = 1 then "  " ++ step else s!"  times {count} ({step})"

/--
Begin each suggestion with a blank line. Use the first target for the title and definition name. For
each run of ASCII letters and digits, capitalise only the first character. Give each target its own
bullet line.

Even for an announcement or observation, replay the path from the initial model to obtain the final
expected response. The assertion checks only that response.
-/
@[rule "Before the final step, the suggestion must group consecutive identical calls. It must check the final step's expected response separately."]
def suggestedScenario (s : Suggestion) (lines : List String) : Prop :=
  let first := s.targets.headD ""
  let words := (first.map fun c => if c.isAlphanum then c else ' ').splitOn " "
  let name := "reaches" ++ String.join (words.map String.capitalize)
  let bullets := s.targets.map ("* " ++ ·)
  lines
    = ["", "/-- Found by `reach`. It reaches:", ""] ++ bullets.dropLast
      ++ [
        bullets.getLast?.getD "" ++ " -/",
        "@[scenario " ++ reprStr ("reaches " ++ first) ++ "]",
        s!"def {name} : Scenario Unit := do"
      ]
      ++ foldedSteps s.steps.dropLast
      ++ ["  let result ← " ++ s.steps.getLast?.getD "", "  expect result = " ++ s.response]

#guard Id.run do
  let targets := ["handed back: added.groupRate is true", "announced: groupRateApplied"]
  let (found, _) := Courses.rulebook.search Courses.chooseStep targets 1 1
  let some (_, path) := found.head?
    | return false
  let labels := found.map Prod.fst
  let steps := path.map fun a => Reach.step Courses.rulebook.vocabularyJson (Lean.toJson a)
  let printed := Courses.rulebook.writeScenario labels path
  return labels == targets && path.length == 4 && found.all (·.2 == path)
    && steps.all ((rules_for% [suggestedCall]).permits ⟨"add", [("amount", "1")]⟩)
    && (rules_for% [suggestedScenario]).permits ⟨targets, steps, ".added 4 true"⟩
      ("" :: printed.splitOn "\n")

structure ProbeSearch where
  written : List String
  random : List String
  suggested : List String
  everything : Bool

/--
reach [--everything] [--tries N] [--places FILE] --with DRIVER [ARGS] requires a picker and a vocabulary. When searching for model suggestions, exclude only initial observations. Targets that written scenarios reach are still eligible. Keep the first action list for each discovery. Remove duplicate lists only among suggestions.

Apply case selectors to written and generated scripts before search. An explicit family selection replaces both with the selected rows. Reject case selectors with --everything. A selector does not restrict new suggestions or further tries.

For suggestions, use titles “from the rules 1”, “from the rules 2”, and so on. For further tries, use “search 1”, “search 2”, and so on. Number all starts consecutively from one. Append -x and the number to the run prefix.
-/
@[rule "Before extending paths, Reglur must run selected written scripts, then selected random scripts, then distinct model suggestions. With --everything, Reglur must omit written scripts."]
def baseline (search : ProbeSearch) (scripts : List String) : Prop :=
  scripts
    = (if search.everything then [] else search.written) ++ search.random
      ++ search.suggested.eraseDups

/--
The driver's reached field lists newly executed places. Ignore places reached during setup. Count each name once across all scripts and driver restarts. With --places FILE, write one name per line. If the driver reported no places, do not create the file.
-/
@[rule "Reglur must list distinct probe names in ascending string order."]
def places (businessHits : List (List String)) (lines : List String) : Prop :=
  lines = businessHits.flatten.eraseDups.mergeSort

structure Attempts where
  tried : Nat
  limit : Nat
  failures : Nat
  interruptions : Nat

/--
The default budget is 300 further tries. Keep prefixes in discovery order. Number tries from zero. If no prefix is available, start with an empty path. Otherwise, for try i, use seed i to draw an index below the number of retained prefixes. Replay the selected prefix in the model.

Start a fresh stream with seed 7919i + 1. Draw a number below 8. Add one to the number. Append that many generated actions. Count disagreements and interruptions across all phases.
-/
@[rule "After three disagreements, three interruptions or the last permitted try, the search must stop."]
def finished (attempts : Attempts) (stop : Bool) : Prop :=
  stop = (attempts.tried ≥ attempts.limit || attempts.failures ≥ 3 || attempts.interruptions ≥ 3)

@[rule "A disagreement must give status 1. Otherwise, an interruption or no probes must give status 2. A successful search must give status 0."]
def probeStatus (input : Attempts × List String) (status : Nat) : Prop :=
  status
    = if input.1.failures > 0 then
        1
      else if input.2.isEmpty || input.1.interruptions > 0 then
        2
      else
        0

#guard (rules_for% [probeStatus]).permits (⟨1, 3, 1, 1⟩, []) 1
#guard (rules_for% [probeStatus]).permits (⟨1, 3, 0, 0⟩, []) 2

/--
The inputs are actions from a sequential path and one-based positions of new discoveries.
Count a reported place even if the response differs. Setup earns no discovery.
If the first invitation reaches a new probe, keep the setup that created
the paid order as well as the invitation.
-/
@[rule "If the prefix through the last new probe has at most 60 actions including setup, Reglur must retain it. Otherwise, Reglur must discard it."]
def retained (input : List String × List Nat) (path : Option (List String)) : Prop :=
  let n := input.2.foldl max 0
  path = if n > 0 && n ≤ 60 then some (input.1.take n) else none

#guard (rules_for% [retained]).permits (["paidOrder", "invite", "claim"], [2])
  (some ["paidOrder", "invite"])

/--
Preserve each group and the choice of observers in a reproducer. The picker
needs a single model, so extend only sequential paths.
-/
@[rule "A counterexample must include the complete failing step, even when earlier steps were simultaneous."]
def failingPath (input : List (List String) × Nat) (path : List (List String)) : Prop :=
  path = input.1.take input.2

#guard (rules_for% [failingPath]).permits ([["a", "b"], ["c"], ["d"]], 2) [["a", "b"], ["c"]]

structure Extension where
  attempt : Nat
  poolSize : Nat

/--
Number the retained paths from zero in discovery order. The prefix draw and the length draw use separate streams. To pick the first new action, continue the length stream from the model that the chosen path produced.
-/
@[rule "If retained paths are available, the search must choose one. Otherwise, it must start with an empty path. It must append one to eight actions."]
def extension (input : Extension) (result : Option Nat × Nat) : Prop :=
  (if input.poolSize = 0 then
     result.1 = none
   else
     ∃ state choice,
       initialise input.attempt state ∧ draw ⟨state, input.poolSize⟩ choice
         ∧ result.1 = some choice.1)
    ∧ length ⟨1, 9, 7919 * input.attempt + 1⟩ result.2

@[evidence "For every attempt, independent prefix and length draws satisfy the extension rule."]
theorem extensionDraws (input : Extension)
    : extension input (
      if input.poolSize = 0 then
        none
      else
        some ((Rng.seeded input.attempt).below input.poolSize).1,
      1 + ((Rng.seeded (7919 * input.attempt + 1)).below 8).1
    ) := by
  constructor
  · split
    · simp_all
    · exact ⟨_, _, seeded _, generated _ _, by simp_all⟩
  · exact ⟨_, _, seeded _, generated _ _, rfl⟩

end ReglurSpec.Exploration
