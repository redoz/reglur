import ReglurSpec.Behaviour
import Fixtures.Signal
import Fixtures.Turnstile

namespace ReglurSpec.Exploration
open Reglur

structure SeededDraw where
  state : Nat
  exclusiveLimit : Nat

@[rule "Start a reproducible stream from the scenario's zero-based seed"]
def initialise (seed state : Nat) : Prop :=
  state = ((seed + 1) * 11400714819323198485) % (2^64)

/-- A picker has type Model → Reglur.Gen Action. Gen α is StateM Rng α. Rng has a Nat field state. Gen.run (gen : Gen α) (seed : Nat) returns the value from Rng.seeded seed, discarding the final state. Use StateT.run gen r to obtain both. Rng.below (r : Rng) (n : Nat) returns the number and next Rng. Gen.below (n : Nat) performs the same draw in the current stream.

With n = 0 return all high 32 bits: Lean's remainder modulo zero is the dividend. With n = 1 return zero. Both advance the state once. -/
@[rule "Advance once per draw and reduce the high 32 bits modulo the requested limit"]
def draw (input : SeededDraw) (result : Nat × Nat) : Prop :=
  result.2 = (input.state * 6364136223846793005 + 1442695040888963407) % (2^64) ∧
  result.1 = (result.2 / (2^32)) % input.exclusiveLimit

instance (input : SeededDraw) (result : Nat × Nat) : Decidable (draw input result) := by
  unfold draw; infer_instance

@[evidence "The seed fixes the initial generator state"]
theorem seeded (seed : Nat) : initialise seed (Rng.seeded seed).state := by rfl

@[evidence "Every draw gives the specified value and next state"]
theorem generated (state limit : Nat) :
    draw ⟨state,limit⟩ ((Rng.below ⟨state⟩ limit).1, (Rng.below ⟨state⟩ limit).2.state) := by
  constructor <;> rfl

structure ChanceDraw where
  state : Nat
  percent : Nat

/-- Gen.chance (percent : Nat) consumes one draw below 100 even for zero or a percentage of 100 or more. -/
@[rule "A chance succeeds exactly when the draw is below the percentage."]
def chance (input : ChanceDraw) (result : Bool × Nat) : Prop :=
  let roll := result.2 / (2^32) % 100
  draw ⟨input.state,100⟩ (roll,result.2) ∧ result.1 = decide (roll < input.percent)

@[evidence "The percentage test advances exactly once even when the answer is certain."]
theorem percentage (input : ChanceDraw) :
    chance input (let (value, next) := StateT.run (Gen.chance input.percent) ⟨input.state⟩
                  (value, next.state)) := by
  exact ⟨⟨rfl, rfl⟩, rfl⟩

structure ChoiceDraw where
  state : Nat
  weights : List Nat

/-- Gen.oneOf (choices : List α) assigns weight one to each position, including repetitions. Gen.weighted (choices : List (Nat × Gen α)) uses the supplied weights. Count positions from zero. The result here is the position and stream state immediately after selection. For oneOf return that value. For weighted run only the selected generator, starting at that state and keeping its final state. A zero weight can never win. -/
@[rule "Choose the first cumulative weight above the draw. No position wins when the total weight is zero."]
def selectedPosition (input : ChoiceDraw) (result : Option Nat × Nat) : Prop :=
  let total := input.weights.sum
  let roll := result.2 / (2^32) % total
  draw ⟨input.state,total⟩ (roll,result.2) ∧
    result.1 = (List.range input.weights.length).find? fun i =>
      roll < (input.weights.take (i + 1)).sum

structure EmptyChoice where
  state : Nat
  fallback : Nat

@[rule "With no eligible choice, consume one draw and return the result type's default without running a branch."]
def emptyChoice (input : EmptyChoice) (result : Nat × Nat) : Prop :=
  result.1 = input.fallback ∧ draw ⟨input.state,0⟩ (result.2 / (2^32), result.2)

run_meta do
  Lean.addDocStringCore ``emptyChoice ("Both oneOf and weighted require [Inhabited α] even for a nonempty list. Use the instance at the call site. The numbers here represent the supplied default and the returned value. An empty list or a list of only zero weights is valid. Do not panic, retry, skip the action or evaluate a zero-weight generator. A selected generator that itself picks from an empty list consumes a second draw. A picker that is not called, for example in a zero-step script, consumes none.\n\n" ++
    "Shoal: the first depth defaults to twelve metres. The next depth is three. Each adjustment defaults to zero without drawing below five. In both steps the offset is the third draw of that step, after the depth and adjustment selections.\n\n```lean\n" ++
    (include_str "../cleanroom/Shoal.lean").trimAscii.toString ++ "\n```")

private def sampled (gen : Gen Nat) (state : Nat) : Nat × Nat :=
  let (value, next) := StateT.run gen ⟨state⟩
  (value, next.state)

@[evidence "Both empty lists use the supplied default and advance once for every starting state."]
theorem emptyLists (input : EmptyChoice) :
    letI : Inhabited Nat := ⟨input.fallback⟩
    emptyChoice input (sampled (Gen.oneOf []) input.state) ∧
    emptyChoice input (sampled (Gen.weighted []) input.state) := by
  constructor <;> exact ⟨rfl, rfl, (Nat.mod_zero _).symm⟩

structure Generation where
  shortest : Nat
  longest : Nat
  seed : Nat

/-- Without pickAction there are no random scripts. The default randomScenarios is zero. Otherwise use seeds 0 through randomScenarios − 1 and titles “random 0”, “random 1”, and so on. Consume the length draw even for a fixed length. Continue that stream to pick from the fresh model, apply the expected outcome and pick from the resulting model. Record each action as a separate thorough step. -/
@[rule "Default to 5 through 34 steps. Include shortest and exclude longest. If longest is not greater, use shortest."]
def length (settings : Generation) (steps : Nat) : Prop :=
  ∃ initial result, initialise settings.seed initial ∧
    draw ⟨initial, max 1 (settings.longest - settings.shortest)⟩ result ∧
    steps = settings.shortest + result.1

@[evidence "A fixed or reversed range always gives the shortest length"]
theorem fixedLength (settings : Generation) (fixed : settings.longest ≤ settings.shortest) :
    length settings settings.shortest := by
  let state := Rng.seeded settings.seed
  let limit := max 1 (settings.longest - settings.shortest)
  let result := state.below limit
  refine ⟨state.state, (result.1,result.2.state), seeded _, generated _ _, ?_⟩
  have one : limit = 1 := by unfold limit; omega
  simp [result,one,Rng.below,Nat.mod_one]

structure Targets where
  possible : List String
  initial : List String
  written : List String
  everything : Bool

/-- reach [--everything] [--models N] [--draws N] requires a vocabulary and picker. If either is absent return 2 before searching or starting any driver, including with --with. Enumerate Boolean values, empty and nonempty lists, absent and present options and every choice case. Descend into fields and items, stopping at recursive references. Do not enumerate numbers or text. For written coverage replay each group in written order and count each action's intermediate observations. Fixtures advance the model but earn no targets. Random scripts do not contribute to written coverage. -/
@[rule "Search for targets not reached initially or by written scripts. With --everything ignore written scripts but keep the initial observations."]
def wanted (targets : Targets) (remaining : List String) : Prop :=
  remaining = targets.possible.filter fun t =>
    !targets.initial.contains t && (targets.everything || !targets.written.contains t)

-- Only setup returns false in the written example. Ignoring its effect
-- would make enter return false instead of true.
#guard Turnstile.rulebook.reachedByScripts (Turnstile.rulebook.scripts.take 1) == ["handed back: true"]

/-- In order, use “handed back”, “announced” and the observer display names. An announcement target describes one item, not the list of notices. Use true then false; missing then there for options; empty then not empty for lists. Visit child fields in declaration order. Separate fields and choice cases with a dot. Append [] to a list path before descending to its items. Options add no path component. -/
@[rule "Name a target by its source, path and value, omitting the path and ‘is’ at the root"]
def targetName (parts : String × String × String) (label : String) : Prop :=
  let (who,path,value) := parts
  label = who ++ ": " ++ (if path.isEmpty then "" else path ++ " is ") ++ value

structure TargetVisit where
  remaining : List String
  encountered : List String

/-- Enumeration orders the possible targets and the missing-target report. Discovery follows actual values: visit the response, each announcement in order and the resulting views. Visit the case or container before its contents, fields in declaration order and list items from first to last. An absent option and an empty list have no children. Keep only the first encounter of each outstanding target.

For example, a print ticket lists whether each page is in colour. With [false, true, false], discover “not empty”, then false, then true. Do not sort these bullets into the true-before-false order used to enumerate possibilities. -/
@[rule "List new targets in encounter order, even when the vocabulary lists them differently."]
def discoveryOrder (visit : TargetVisit) (labels : List String) : Prop :=
  labels = (visit.encountered.filter (visit.remaining.contains ·)).eraseDups

#guard (rules_for% [discoveryOrder]).permits
  ⟨["empty", "not empty", "true", "false"], ["queued", "not empty", "false", "true", "false"]⟩
  ["not empty", "false", "true"]

#guard [("handed back","","changed"), ("handed back","changed.high","true"),
    ("signal panel","lights[]","false")].all fun parts =>
  let label := Reach.label parts.1 parts.2.1 parts.2.2
  letI : Decidable (targetName parts label) := by unfold targetName; infer_instance
  decide (targetName parts label) && Signal.rulebook.everythingToReach.contains label

structure Visit where
  modelIndex : Nat
  draws : Nat

/-- Visit distinct models breadth first, at most 5000 by default. Number visits from zero. For each seed run the picker on the visited model with no length draw. Keep the first occurrence of each action, in draw order. Enqueue only the immediate successor if new. On visits 0 through 49 repeat each action before trying the next, up to 60 executions in total. Check the response, each notice and resulting views before stopping on an unchanged model. Stop when all targets are found. Print suggested Lean scenarios. An unsuccessful search is not proof of impossibility and returns 0. -/
@[rule "By default sample 40 actions per model. Assign consecutive seeds in visit order."]
def samples (visit : Visit) (seeds : List Nat) : Prop :=
  seeds = (List.range visit.draws).map (visit.modelIndex * visit.draws + ·)

@[rule "For the signal, distinguish a random script from the first search path to saturation"]
def signal (randomZero firstPath : List Nat) : Prop :=
  randomZero = [3,1,2] ∧ firstPath = List.replicate 8 1

run_meta do
  Lean.addDocStringCore ``signal ("Seed 0 draws a length of three, then increases of 3, 1 and 2. In model search the first draw picks an increase of 1. Seven repetitions fill the signal. Only the eighth returns saturated. A first witness need not be shortest. Expand for the complete source.\n\n```lean\n" ++
    (include_str "../Fixtures/Signal.lean").trimAscii.toString ++ "\n```")

#guard Id.run do
  let generated := Signal.rulebook.randomScript Signal.chooseStep 0
  let ([( _,path)],1) := Signal.rulebook.search Signal.chooseStep ["handed back: saturated"] 1 1
    | return false
  let amounts := fun (xs : List Signal.Action) => xs.map fun
    | .raiseBy n => n
    | .clear => 0
  let randomZero := amounts (generated.steps.flatMap (·.actions))
  letI : Decidable (signal randomZero (amounts path)) := by unfold signal; infer_instance
  return decide (signal randomZero (amounts path))

structure SearchReport where
  book : String
  total : Nat
  everything : Bool
  visits : Nat
  found : Nat
  missing : List (String × Option String)

/-- For model search count targets, not distinct paths. The initial count includes initial observations in both modes. Keep missing targets in vocabulary order. Name only the first random script reaching each missing target. A random hit does not change any count. Omit empty sections. Print each line including the last with a newline. -/
@[rule "Report coverage and visits before listing missing targets and suggested scenarios."]
def searchReport (r : SearchReport) (lines : List String) : Prop :=
  let known := r.total - r.found - r.missing.length
  let heading := if r.everything then "there from the start" else "reached by the written scenarios"
  let missing := if r.missing.isEmpty then [] else
    ["", "Not found. Either the rules cannot do it, or the search did not go far enough:"] ++
    r.missing.map fun (target, hit) =>
      "  " ++ target ++ (hit.map fun title => s!"   (the scenario \"{title}\" reaches it)").getD ""
  lines = [s!"rulebook \"{r.book}\": {r.total} things to reach", s!"  {known} {heading}",
    s!"  {r.found} more found by searching {r.visits} models", s!"  {r.missing.length} not found"] ++
    missing ++ (if r.found = 0 then [] else ["", "Scenarios for what was found:"])

/-- Each discovery pairs its label with the first complete action list that reached it. Here a number identifies an action list by equality of the actions and their inputs, not by the spelling of the printed steps. Keep paths and labels in first discovery order. -/
@[rule "Suggest one scenario per distinct path and list every new target it reaches."]
def suggestionGroups (found : List (String × Nat)) (groups : List (Nat × List String)) : Prop :=
  groups = (found.map Prod.snd).eraseDups.map fun path =>
    (path, found.filterMap fun (label, witness) => if witness = path then some label else none)

structure SuggestedCall where
  action : String
  inputs : List (String × String)

def argument (value : String) : String :=
  if (value.contains ' ' || value.startsWith "-") &&
      !["[", "{", "\""].any (value.startsWith ·) then "(" ++ value ++ ")" else value

/-- Use the Lean action name and input order from the vocabulary. Include defaults. Write numbers and Booleans as literals and strings with escapes. Use the handle index and original own-name text. Write lists as [a, b], options as none or some followed by one argument, records as { field := value, other := value } and choices as .tag followed by positional arguments in field order. Parenthesize a positional argument starting with a minus or containing a space, except lists, records and quoted strings. Named inputs already delimit their values. -/
@[rule "Print a single input positionally. Name every input when there is more than one."]
def suggestedCall (step : SuggestedCall) (line : String) : Prop :=
  line = match step.inputs with
    | [] => step.action
    | [(_, value)] => step.action ++ " " ++ argument value
    | inputs => step.action ++ String.join (inputs.map fun (key, value) => s!" ({key} := {value})")

structure Suggestion where
  targets : List String
  steps : List String
  response : String

def foldedSteps (steps : List String) : List String :=
  let runs := steps.foldr (fun step (rest : List (String × Nat)) =>
    match rest with
    | (next, count) :: tail =>
      if step = next then (step, count+1) :: tail else (step, 1) :: rest
    | [] => [(step, 1)]) []
  runs.map fun (step, count) =>
    if count = 1 then "  " ++ step else s!"  times {count} ({step})"

@[rule "Fold consecutive identical calls before the final step. Check its expected response separately."]
def suggestedScenario (s : Suggestion) (lines : List String) : Prop :=
  let first := s.targets.headD ""
  let words := (first.map fun c => if c.isAlphanum then c else ' ').splitOn " "
  let name := "reaches" ++ String.join (words.map String.capitalize)
  let bullets := s.targets.map ("* " ++ ·)
  lines = ["", "/-- Found by `reach`. It reaches:", ""] ++ bullets.dropLast ++
    [bullets.getLast?.getD "" ++ " -/",
    "@[scenario " ++ reprStr ("reaches " ++ first) ++ "]",
    s!"def {name} : Scenario Unit := do"] ++ foldedSteps s.steps.dropLast ++
    ["  let result ← " ++ s.steps.getLast?.getD "", "  expect result = " ++ s.response]

run_meta do
  Lean.addDocStringCore ``suggestedScenario ("Begin each suggestion with a blank line. Use the first target for the title and definition name. Capitalize the first character of each run of ASCII letters and digits, keeping the rest unchanged. Replay from the initial model to obtain the last response, even if the discovery is an announcement or observation. The assertion checks only that response. Each target has its own bullet line.\n\nLibrary hold: reach --models 8 --draws 9 finds ten new targets in two model visits. Five paths suffice. The third incorrect PIN locks the hold, alerts staff and changes the shelf. Print the first two attempts together and bind the third result. Insert the suggestions before declare_rulebook.\n\n```lean\n" ++
    (include_str "../cleanroom/LibraryHold.lean").trimAscii.toString ++ "\n```")

#guard Id.run do
  let targets := ["handed back: changed.high is true", "announced: false"]
  let (found, _) := Signal.rulebook.search Signal.chooseStep targets 1 1
  let some (_, path) := found.head? | return false
  let labels := found.map Prod.fst
  let steps := path.map fun a => Reach.step Signal.rulebook.vocabularyJson (Lean.toJson a)
  let printed := Signal.rulebook.writeScenario labels path
  return labels == targets && path.length == 4 && found.all (·.2 == path) &&
    steps.all ((rules_for% [suggestedCall]).permits ⟨"raiseBy", [("amount", "1")]⟩) &&
    (rules_for% [suggestedScenario]).permits ⟨targets, steps, ".changed true"⟩
      ("" :: printed.splitOn "\n")

structure ProbeSearch where
  written : List String
  random : List String
  suggested : List String
  everything : Bool

/-- reach [--everything] [--tries N] [--places FILE] --with DRIVER [ARGS] requires a picker and vocabulary. Search for model suggestions excluding only initial observations, even if a written scenario reaches the same target. Keep the first action list for each discovery, removing duplicate lists only among suggestions. Use titles “from the rules 1”, “from the rules 2”, then “search 1”, “search 2” for further tries. Number all starts consecutively from one, appending -x and the number to the run prefix. -/
@[rule "Before extending paths, run written scripts unless excluded, then random scripts, then distinct model suggestions"]
def baseline (search : ProbeSearch) (scripts : List String) : Prop :=
  scripts = (if search.everything then [] else search.written) ++ search.random ++ search.suggested.eraseDups

/-- The driver's reached field lists newly executed places. Ignore setup hits. Count each name once across all scripts and driver restarts. With --places FILE, write one name per line. If no place was reported, do not create the file. -/
@[rule "List distinct probe names in ascending string order"]
def places (businessHits : List (List String)) (lines : List String) : Prop :=
  lines = businessHits.flatten.eraseDups.mergeSort

structure Attempts where
  tried : Nat
  limit : Nat
  failures : Nat
  interruptions : Nat

/-- Default to 300 further tries. Keep prefixes in discovery order. For try i starting at zero, draw below the number of retained prefixes with seed i, or start empty if none. Replay its model, then with a fresh stream seeded by 7919i + 1 draw below 8, add one and append that many generated actions. Count disagreements and interruptions across all phases. -/
@[rule "Stop after three disagreements, three interruptions or exhaustion of the search budget"]
def finished (attempts : Attempts) (stop : Bool) : Prop :=
  stop = (attempts.tried ≥ attempts.limit || attempts.failures ≥ 3 || attempts.interruptions ≥ 3)

@[rule "Without any probe discoveries return 2. Otherwise return 1 for disagreement, 2 for interruption and 0 for success."]
def probeStatus (input : Attempts × List String) (status : Nat) : Prop :=
  status = if input.2.isEmpty then 2 else if input.1.failures > 0 then 1
    else if input.1.interruptions > 0 then 2 else 0

@[rule "Retain the prefix through the last new probe, including setup, only if it contains at most 60 actions"]
def retained (input : List String × List Nat) (path : Option (List String)) : Prop :=
  let n := input.2.foldl max 0
  path = if n > 0 && n ≤ 60 then some (input.1.take n) else none

run_meta do
  Lean.addDocStringCore ``retained ("The inputs are the actions and the one-based positions of new discoveries. A reported place counts even when the response disagrees. A fixture cannot claim a discovery but may be needed to reproduce one. In Prepaid entry, a new probe on enter retains both prepare and enter. Expand for the weighted picker and fixed-length example.\n\n```lean\n" ++
    (include_str "../Fixtures/Turnstile.lean").trimAscii.toString ++ "\n```")

structure Extension where
  attempt : Nat
  poolSize : Nat

/-- Number the retained paths from zero in discovery order. The prefix draw and the length draw use separate streams. Continue the length stream when picking the first new action, using the model left by the chosen path. -/
@[rule "Choose an existing path when available and extend it by one through eight actions"]
def extension (input : Extension) (result : Option Nat × Nat) : Prop :=
  (if input.poolSize = 0 then result.1 = none
   else ∃ state choice, initialise input.attempt state ∧
      draw ⟨state,input.poolSize⟩ choice ∧ result.1 = some choice.1) ∧
    length ⟨1,9,7919 * input.attempt + 1⟩ result.2

@[evidence "Independent prefix and length draws satisfy the extension rule for every attempt"]
theorem extensionDraws (input : Extension) :
    extension input
      (if input.poolSize = 0 then none
       else some ((Rng.seeded input.attempt).below input.poolSize).1,
       1 + ((Rng.seeded (7919 * input.attempt + 1)).below 8).1) := by
  constructor
  · split
    · simp_all
    · exact ⟨_, _, seeded _, generated _ _, by simp_all⟩
  · exact ⟨_, _, seeded _, generated _ _, rfl⟩

end ReglurSpec.Exploration
