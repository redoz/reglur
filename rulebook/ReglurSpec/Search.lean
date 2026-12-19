import ReglurSpec.Behaviour

namespace ReglurSpec.Exploration
open Reglur

structure SeededDraw where
  state : Nat
  exclusiveLimit : Nat

@[rule "Start a reproducible stream from the scenario's zero-based seed"]
def initialise (seed state : Nat) : Prop :=
  state = ((seed + 1) * 11400714819323198485) % (2^64)

/-- Below n consumes one draw. Chance p compares a draw below 100 with p. Choose from a nonempty list by zero-based index. For weighted choices use a draw below the total weight and the first cumulative weight strictly above the draw. Continue the same stream inside the chosen generator. -/
@[rule "Advance once per draw and reduce the high 32 bits modulo the requested limit"]
def draw (input : SeededDraw) (result : Nat × Nat) : Prop :=
  result.2 = (input.state * 6364136223846793005 + 1442695040888963407) % (2^64) ∧
  result.1 = (result.2 / (2^32)) % input.exclusiveLimit

@[evidence "The seed fixes the initial generator state"]
theorem seeded (seed : Nat) : initialise seed (Rng.seeded seed).state := by rfl

@[evidence "Every draw gives the specified value and next state"]
theorem generated (state limit : Nat) :
    draw ⟨state,limit⟩ ((Rng.below ⟨state⟩ limit).1, (Rng.below ⟨state⟩ limit).2.state) := by
  constructor <;> rfl

structure Generation where
  shortest : Nat
  longest : Nat
  seed : Nat

/-- Without pickAction there are no random scripts. Otherwise use seeds 0 through randomScenarios − 1 and titles “random 0”, “random 1”, and so on. After the length draw, pick from the fresh model, apply the prediction and pick from the resulting model. Record each action as a separate thorough step. -/
@[rule "Default to 5 through 34 steps. Include shortest and exclude longest. If longest is not greater, use shortest."]
def length (settings : Generation) (steps : Nat) : Prop :=
  ∃ initial result, initialise settings.seed initial ∧
    draw ⟨initial, max 1 (settings.longest - settings.shortest)⟩ result ∧
    steps = settings.shortest + result.1

structure Targets where
  possible : List String
  initial : List String
  written : List String
  everything : Bool

/-- reach [--everything] [--models N] [--draws N] requires a vocabulary and picker. For returned values, announcements and each observer, enumerate both Boolean values, empty and nonempty lists, absent and present options and every choice case. Descend into fields and items, stopping at recursive references. Do not enumerate numbers or text. -/
@[rule "Search for targets not reached initially or by written scripts. With --everything ignore written scripts but keep the initial observations."]
def wanted (targets : Targets) (remaining : List String) : Prop :=
  remaining = targets.possible.filter fun t =>
    !targets.initial.contains t && (targets.everything || !targets.written.contains t)

structure Visit where
  modelIndex : Nat
  draws : Nat

/-- Visit distinct models breadth first, at most 5000 by default. Try each distinct sampled action once per model. At the first 50 models also repeat that action up to 60 times in total or until stable. Group discoveries by the first path found. Print suggested Lean scenarios. An unsuccessful search is not proof of impossibility and returns 0. -/
@[rule "By default sample 40 actions per model. Assign consecutive seeds in visit order."]
def samples (visit : Visit) (seeds : List Nat) : Prop :=
  seeds = (List.range visit.draws).map (visit.modelIndex * visit.draws + ·)

structure ProbeSearch where
  written : List String
  random : List String
  suggested : List String
  everything : Bool

/-- reach [--everything] [--tries N] [--places FILE] --with DRIVER [ARGS] requires a picker and vocabulary. The driver reports newly executed probe names in reached. Deduplicate across driver restarts. Ignore fixture hits. Write one place per line. No reported places gives status 2. -/
@[rule "Before extending paths, run written scripts unless excluded, then random scripts, then distinct model suggestions"]
def baseline (search : ProbeSearch) (scripts : List String) : Prop :=
  scripts = (if search.everything then [] else search.written) ++ search.random ++ search.suggested.eraseDups

structure Attempts where
  tried : Nat
  limit : Nat
  failures : Nat
  interruptions : Nat

/-- Default to 300 further tries. Retain the prefix through the last discovery if it contains at most 60 actions. For try i starting at zero, select a retained prefix with seed i or start empty. Replay its model, then with seed 7919i + 1 append one to eight generated actions. -/
@[rule "Stop after three disagreements, three interruptions or exhaustion of the search budget"]
def finished (attempts : Attempts) (stop : Bool) : Prop :=
  stop = (attempts.tried ≥ attempts.limit || attempts.failures ≥ 3 || attempts.interruptions ≥ 3)

end ReglurSpec.Exploration
