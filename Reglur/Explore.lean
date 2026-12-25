import Reglur.Runner
import Reglur.Reach

/-!
# Searching the system under test for code nobody has reached

`reach` on its own searches the rules. This searches the system under test
(SUT). It needs a driver whose SUT carries probes: then every answer says
which places in the SUT's code were reached for the first time.

The search keeps the lists of actions that reached something new, and makes
new lists by adding a few more actions, picked by the rulebook's own picker,
to one it has kept. A list that reaches nothing new is dropped. This is how a
fuzzer works, with one difference: every step is still checked against the
rules. So a list that makes the SUT disagree with the rules is found on the
way, and is its own reproduction.

It runs in four parts, so that what each adds can be seen:

1. the written scenarios,
2. the random scenarios,
3. the lists of actions that the search of the rules suggests: the shortest
   way to each thing the rules can hand back, announce or show,
4. the search proper, building on whatever reached something new.

Adding actions at random to a kept list finds little that random scenarios do
not. What the rules can do is a better guide to what the SUT's code can do, so
the third part comes first.

For each list of the last two parts that reached something new, it writes a
scenario.
-/

namespace Reglur

open Lean

variable {Model Action Returned Announced : Type}
variable [BEq Model] [BEq Action] [ToJson Action] [ToJson Returned] [ToJson Announced]

/-- What a search of the SUT found. -/
structure Explored (Action : Type) where
  /-- Every place reached so far. -/
  places : Std.HashSet String := {}
  /-- Lists of actions that reached something new, to build on. -/
  kept : Array (List (Step Action)) := #[]
  /-- What the search found: the places, and the actions that reached them. -/
  finds : Array (List String × List (Step Action)) := #[]
  failures : Array (Failure × List (Step Action)) := #[]
  cutShort : Nat := 0
  steps : Nat := 0

/-- A script of single steps from a list of actions. -/
def scriptOf (name : String) (actions : List Action) : Script Action := {
  name := name
  steps := actions.map fun action => .one action true
}

/-- The `reach --with` command. -/
def Rulebook.explore
    (book : Rulebook Model Action Returned Announced) (command : String) (arguments : Array String)
    (tries : Nat) (word : String)
    (placesFile : Option String := none) (everything : Bool := false) (limits : Limits := {})
    (selection : Selection := {})
    : IO UInt32 := do
  if book.vocabulary.isNone then
    IO.eprintln "this rulebook has no vocabulary: it was not made with `declare_rulebook`"
    return 2
  let some pick := book.pickAction
    | IO.eprintln "this rulebook has no `pickAction`, so there is nothing to search with"
      return 2
  IO.ofExcept book.validateGoals
  let baseline ← IO.ofExcept (book.searchBaseline selection everything true)
  let (seeds, examples) := baseline.partition (·.origin matches .generated _)
  let written := examples.map PlannedCase.script
  let random := seeds.map PlannedCase.script
  -- The shortest way to everything the rules can do, each as a script.
  let toReach := book.everythingToReach.filter (! (book.reachedByModel book.start).contains ·)
  let suggested :=
    ((book.search pick toReach).1.map (·.2)).eraseDups.zipIdx.map fun (actions, index) =>
      scriptOf s!"from the rules {index + 1}" actions
  let scripted := (written ++ random ++ suggested).toArray
  let examplesEnd := written.length
  let baselineEnd := examplesEnd + random.length
  let mut state : Explored Action := {}
  let mut current : Option Driver := none
  -- Run one list of actions, and note what it reached that was new.
  let mut afterWritten := 0
  let mut afterRandom := 0
  let mut afterSuggested := 0
  let mut round := 0
  let total := scripted.size + tries
  while round < total do
    -- From here on, what is found is new to the scenarios there already are.
    let searching := round >= baselineEnd
    -- What to run this time: a script as it is, or a kept list with more added.
    let script : Script Action ←
      if round < scripted.size then
        pure (scripted[round]?.getD (scriptOf "" []))
      else
        let seed := round - scripted.size
        let base :=
          if state.kept.isEmpty then
            []
          else
            state.kept[Gen.run (Gen.below state.kept.size) seed]?.getD []
        let model :=
          base.foldl
            (fun model step => step.actions.foldl (fun m a => (book.perform m a).model) model)
            book.start
        let more :=
          Gen.run (seed := seed * 7919 + 1) do
            let count ← Gen.below 8
            book.randomActions pick (count + 1) model
        pure ⟨s!"search {seed + 1}", base ++ more.map (.one · true)⟩
    let reached ← IO.mkRef (#[] : Array (Nat × String))
    let driver ←
      try
        match current with
        | some driver => pure driver
        | none => Driver.connect command arguments book.fingerprint limits
      catch problem =>
        IO.eprintln (toString problem)
        state := { state with cutShort := state.cutShort + 1 }
        break
    current := some driver
    let (steps, ending) ←
      try
        book.runScript driver script s!"{word}-x{round + 1}" limits (some reached)
      catch problem =>
        driver.dismiss
        current := none
        IO.eprintln (toString problem)
        state := { state with cutShort := state.cutShort + 1 }
        break
    state := { state with steps := state.steps + steps }
    -- The places that are new, and the last step that reached one.
    let mut fresh : List String := []
    let mut lastStep := 0
    for (step, place) in ← reached.get do
      if ! state.places.contains place then
        state := { state with places := state.places.insert place }
        fresh := fresh ++ [place]
        lastStep := max lastStep step
    match ending with
    | .passed => pure ()
    | .broken broken => throw (IO.userError broken.describe)
    | .failed failure =>
      state := {
        state with
        failures := state.failures.push (failure, script.steps.take failure.step)
      }
    | .cutShort cut =>
      -- The driver has been stopped. A new one starts counting places afresh,
      -- which is harmless: the ones already seen are not new.
      state := { state with cutShort := state.cutShort + 1 }
      IO.eprintln cut.describe
      driver.dismiss
      current := none
    if !fresh.isEmpty then
      -- Keep the list up to the last step that reached something, without
      -- steps taken together, which the search does not build on.
      let useful := script.steps.take lastStep
      if useful.length <= 60 && ! useful.any Step.isTogether then
        state := { state with kept := state.kept.push useful }
      if searching then state := { state with finds := state.finds.push (fresh, useful) }
    round := round + 1
    if round == examplesEnd then afterWritten := state.places.size
    if round == baselineEnd then afterRandom := state.places.size
    if round == scripted.size then afterSuggested := state.places.size
    if state.failures.size >= 3 || state.cutShort >= 3 then break
  if let some driver := current then
    try
      driver.shutdown
    catch problem =>
      IO.eprintln (toString problem)
      state := { state with cutShort := state.cutShort + 1 }

  if state.places.isEmpty then
    IO.eprintln
      ("the driver named no places in the SUT's code: it has to be built with probes. "
        ++ "For a C# driver that is `dotnet build -p:ReglurProbes=true`")
    if state.failures.isEmpty then return 2
  IO.println s!"rulebook \"{book.name}\": places reached in the SUT's code"
  let source := if selection.families.isEmpty then "written scenarios" else "family rows"
  IO.println s!"  {afterWritten} by the {written.length} {source}"
  IO.println s!"  {afterRandom - afterWritten} more by the {random.length} random scenarios"
  IO.println
    (s!"  {afterSuggested - afterRandom} more by the {suggested.length} lists of actions "
      ++ "that the search of the rules suggests")
  IO.println
    (s!"  {state.places.size - afterSuggested} more by searching further, in "
      ++ s!"{round - scripted.size} tries")
  IO.println s!"  {state.steps} steps carried out"
  -- Every place reached, one to a line, to set beside the list of all places
  -- that the probes tool wrote.
  if let some file := placesFile.filter (fun _ => !state.places.isEmpty) then
    IO.FS.writeFile file ("\n".intercalate (state.places.toList.mergeSort (· ≤ ·)) ++ "\n")
  for (failure, steps) in state.failures do
    IO.println ""
    IO.println failure.describe
    IO.println ""
    IO.println "The steps that lead there, as a scenario:"
    IO.println ""
    IO.println (book.writeSteps [s!"a failure: {failure.mismatch.what}"] steps)
  if !state.finds.isEmpty then
    IO.println ""
    IO.println "Scenarios for what the search reached:"
    for (places, steps) in state.finds do
      IO.println ""
      IO.println (book.writeSteps (places.map fun place => s!"the SUT's code at {place}") steps)
  return
    if !state.failures.isEmpty then
      1
    else if state.cutShort > 0 then
      2
    else
      0

end Reglur
