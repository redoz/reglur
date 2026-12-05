import Reglur.Definition
import Reglur.Wire

/-!
# Running scripts against the system under test

The runner works through each script. At every step it asks the rulebook what
should happen, asks the driver what did happen, and compares.
-/

namespace Reglur

open Lean

/-- A running driver: a separate program that carries out actions on the real
system under test (SUT) and reports what it sees. -/
structure Driver where
  toDriver   : IO.FS.Handle
  fromDriver : IO.FS.Handle
  wait       : IO UInt32

def Driver.launch (command : String) (arguments : Array String) : IO Driver := do
  let child ← IO.Process.spawn
    { cmd := command, args := arguments, stdin := .piped, stdout := .piped, stderr := .inherit }
  return { toDriver := child.stdin, fromDriver := child.stdout, wait := child.wait }

def Driver.tell (driver : Driver) (request : Json) : IO Unit := do
  driver.toDriver.putStrLn request.compress
  driver.toDriver.flush

def Driver.ask (driver : Driver) (request : Json) : IO Json := do
  driver.tell request
  let line ← driver.fromDriver.getLine
  if line.isEmpty then
    throw (IO.userError "the driver stopped without answering")
  match Json.parse line with
  | .ok reply => return reply
  | .error problem =>
    throw (IO.userError s!"the driver's answer is not JSON ({problem}): {line.trimAscii}")

/-- Greet a driver that has just been launched, and refuse it if it speaks
another version of the conversation or was built from another vocabulary. -/
def Driver.greet (driver : Driver) (fingerprint : Option String) : IO Unit := do
  let ours := match fingerprint with
    | some fingerprint => Json.str fingerprint
    | none => Json.null
  let reply ← driver.ask
    (Json.mkObj [("hello", Json.mkObj [("protocol", protocol), ("fingerprint", ours)])])
  let .ok hello := reply.getObjVal? "hello"
    | throw (IO.userError s!"expected a greeting from the driver, got {reply.compress}")
  let theirProtocol := hello.getObjValD "protocol"
  if !sameJson theirProtocol (toJson protocol) then
    throw (IO.userError
      s!"the driver speaks version {theirProtocol.compress} of the protocol, and this runner version {protocol}")
  let theirs := hello.getObjValD "fingerprint"
  if !ours.isNull && !theirs.isNull && !sameJson ours theirs then
    throw (IO.userError (
      s!"the driver was built from another vocabulary (its fingerprint is {theirs.compress}, " ++
      s!"the rulebook's is {ours.compress}): write the vocabulary out again and rebuild the driver"))

/-- One place where the SUT and the rulebook disagree. -/
structure Mismatch where
  what     : String          -- which of the checked things differs
  observer : Option String   -- who saw it, when an observer did
  expected : Json
  actual   : Json

/-- A script that failed, and where. -/
structure Failure where
  script   : String
  run      : String   -- the run's own text, to search the SUT's logs for
  step     : Nat
  steps    : Nat
  action   : String   -- how the action reads: its title, or else its JSON
  mismatch : Mismatch

def Failure.describe (failure : Failure) : String :=
  let seenBy := match failure.mismatch.observer with
    | some observer => s!", as seen by {observer}"
    | none => ""
  s!"FAIL  {failure.script}   (run {failure.run})\n" ++
  s!"      step {failure.step} of {failure.steps}: {failure.action}\n" ++
  s!"      {failure.mismatch.what}{seenBy}\n" ++
  s!"        the rulebook says: {failure.mismatch.expected.compress}\n" ++
  s!"        the SUT shows:     {failure.mismatch.actual.compress}"

/-- Where what an observer reported differs from what it should see. When both
are made of named parts, this is the first part that differs. -/
def difference (observer : String) (expected actual : Json) : Option Mismatch :=
  if sameJson expected actual then none
  else
    let whole : Mismatch :=
      { what := "what it sees", observer := some observer, expected := expected, actual := actual }
    match expected.getObj?, actual.getObj? with
    | .ok expectedParts, .ok actualParts =>
      let names := (expectedParts.toList.map (·.1) ++ actualParts.toList.map (·.1)).eraseDups
      let differing := names.find? fun name =>
        !sameJson (expected.getObjValD name) (actual.getObjValD name)
      match differing with
      | some name =>
        some { what := name, observer := some observer,
               expected := expected.getObjValD name, actual := actual.getObjValD name }
      | none => some whole
    | _, _ => some whole

/-- What the rules expect, with every handle replaced by the SUT's name for
it, after learning whatever names the SUT shows here for the first time. -/
def settle (names : Names) (expected actual : Json) : Names × Json :=
  let names := names.learn expected actual
  (names, names.fill Names.yetToBeNamed expected)

/-- Compare a driver's answer to one step with what the rulebook expects.
Returns the names learned on the way, and the first disagreement, if any. -/
def checkAnswer (names : Names) (returned announced : Json) (sightings : List (String × Json))
    (answer : Json) : Except String (Names × Option Mismatch) := do
  let performed ← answer.getObjVal? "performed"
  let actualReturned ← performed.getObjVal? "returned"
  let (names, returned) := settle names returned actualReturned
  if !sameJson actualReturned returned then
    return (names, some { what := "what it handed back", observer := none,
                          expected := returned, actual := actualReturned })
  let actualAnnounced := performed.getObjValD "announced"
  let (names, announced) := settle names announced actualAnnounced
  if !actualAnnounced.isNull && !sameJson actualAnnounced announced then
    return (names, some { what := "what it announced", observer := none,
                          expected := announced, actual := actualAnnounced })
  let mut names := names
  let mut reported : List (String × Json) := []
  for sighting in ← (← performed.getObjVal? "sightings").getArr? do
    let observer ← (← sighting.getObjVal? "observer").getStr?
    if !sightings.any (·.1 == observer) then
      throw s!"a sighting from \"{observer}\", which is not one of the observers expected here"
    reported := (observer, ← sighting.getObjVal? "view") :: reported
  for (observer, expected) in sightings do
    match reported.lookup observer with
    | none => throw s!"no sighting from \"{observer}\""
    | some actual =>
      let (learned, expected) := settle names expected actual
      names := learned
      if let some mismatch := difference observer expected actual then
        return (names, some mismatch)
  return (names, none)

variable {World Action Returned Announced : Type}
variable [ToJson Action] [ToJson Returned] [ToJson Announced]

/-- Run one script from a fresh start. `run` is the text that sets this run
apart from every other. Returns how many steps were carried out, and the
failure if there was one. -/
def Rulebook.runScript (book : Rulebook World Action Returned Announced) (driver : Driver)
    (script : Script Action) (run : String) : IO (Nat × Option Failure) := do
  let started ← driver.ask (toJson (Request.start script.name run : Request Action))
  if !sameJson started (Json.str "started") then
    throw (IO.userError s!"expected \"started\" from the driver, got {started.compress}")
  let mut world := book.start
  let mut names : Names := []
  let mut step := 0
  for next in script.steps do
    step := step + 1
    let outcome := book.perform world next.action
    let sightings := (book.observers.filter fun observer => next.thorough || !observer.slow).map
      fun observer => (observer.name, observer.sees outcome.world)
    let request := names.fill Names.neverNamed (toJson (Request.perform next.action next.thorough))
    let answer ← driver.ask request
    match checkAnswer names (toJson outcome.returned) (toJson outcome.announced) sightings answer with
    | .error problem =>
      throw (IO.userError s!"the driver's answer has the wrong shape ({problem}): {answer.compress}")
    | .ok (_, some mismatch) =>
      return (step, some { script := script.name, run := run, step := step,
                           steps := script.steps.length,
                           action := (book.title next.action).getD (shown next.action),
                           mismatch := mismatch })
    | .ok (learned, none) => names := learned
    world := outcome.world
  return (step, none)

/-- What came of running some scripts with one driver. -/
structure Results where
  passed   : Nat := 0
  steps    : Nat := 0             -- steps actually carried out
  failures : Array Failure := #[]

def Results.merge (a b : Results) : Results :=
  { passed := a.passed + b.passed, steps := a.steps + b.steps,
    failures := a.failures ++ b.failures }

/-- Start one driver and run the given scripts with it, one after another.
Each script comes with the text that sets its run apart. -/
def Rulebook.runAll (book : Rulebook World Action Returned Announced)
    (command : String) (arguments : Array String) (scripts : List (Script Action × String)) :
    IO Results := do
  let driver ← Driver.launch command arguments
  driver.greet book.fingerprint
  let mut results : Results := {}
  for (script, run) in scripts do
    let (steps, failure?) ← runScript book driver script run
    results := { results with steps := results.steps + steps }
    match failure? with
    | none => results := { results with passed := results.passed + 1 }
    | some failure => results := { results with failures := results.failures.push failure }
  driver.tell (toJson (Request.stop : Request Action))
  let _ ← driver.wait
  return results

end Reglur
