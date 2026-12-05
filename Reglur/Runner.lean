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
  /-- Whether the step was several actions taken together. Then no order of
  them gives what the SUT shows, and the mismatch is from the order they were
  written in. -/
  together : Bool := false

def Failure.describe (failure : Failure) : String :=
  let seenBy := match failure.mismatch.observer with
    | some observer => s!", as seen by {observer}"
    | none => ""
  s!"FAIL  {failure.script}   (run {failure.run})\n" ++
  s!"      step {failure.step} of {failure.steps}: {failure.action}\n" ++
  s!"      {failure.mismatch.what}{seenBy}\n" ++
  s!"        the rulebook says: {failure.mismatch.expected.compress}\n" ++
  s!"        the SUT shows:     {failure.mismatch.actual.compress}" ++
  (if failure.together then
    "\n      in no order do the rules give what the SUT shows; the one above is the order as written"
   else "")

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
    (answer : Json) (key : String := "performed") : Except String (Names × Option Mismatch) := do
  let performed ← answer.getObjVal? key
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
variable [BEq World] [ToJson Action] [ToJson Returned] [ToJson Announced]

/-- One way things may stand, as far as the runner can tell: the world the
rules say there is, and the names learned for its handles. After steps taken
together there can be more than one, until what the SUT shows rules some out. -/
structure Possibility (World : Type) where
  world : World
  names : Names

/-- What the rules say one step gives, from one possibility, with the actions
of the step taken in the given order: the request to send, what should be
handed back and announced, and the world that leaves. -/
def Rulebook.foresee (book : Rulebook World Action Returned Announced)
    (possibility : Possibility World) (step : Step Action) (order : List Nat) :
    Json × Json × Json × World :=
  match step.actions with
  | [action] =>
    let outcome := book.perform possibility.world action
    (toJson (Request.perform action step.thorough), toJson outcome.returned,
     toJson outcome.announced, outcome.world)
  | actions =>
    let (world, handedBack, announced) := order.foldl
      (fun (world, handedBack, announced) place =>
        match actions[place]? with
        | some action =>
          let outcome := book.perform world action
          (outcome.world, (place, toJson outcome.returned) :: handedBack,
           announced ++ outcome.announced.map toJson)
        | none => (world, handedBack, announced))
      (possibility.world, [], [])
    let inListedOrder := (List.range actions.length).map fun place =>
      (handedBack.lookup place).getD Json.null
    (toJson (Request.together actions step.thorough), Json.arr inListedOrder.toArray,
     Json.arr announced.toArray, world)

/-- How a step reads in a report. -/
def Rulebook.describeStep (book : Rulebook World Action Returned Announced) (step : Step Action) :
    String :=
  let each := step.actions.map fun action => (book.title action).getD (shown action)
  match each with
  | [one] => one
  | several => "together: " ++ " | ".intercalate several

/-- Whether two sets of learned names say the same. -/
def sameNames (a b : Names) : Bool := a.length == b.length && a.all b.contains

def Possibility.same (a b : Possibility World) : Bool :=
  a.world == b.world && sameNames a.names b.names

/-- Part of the way through steps taken together, while looking for the orders
the rules allow. -/
structure Partway (World : Type) where
  world      : World
  names      : Names
  /-- The places of the actions still to come. -/
  remaining  : List Nat
  /-- What the rules say each action taken so far handed back. -/
  handedBack : List (Nat × Json)
  /-- What the rules say was announced so far, in order. -/
  announced  : List Json

/-- Every way the rules allow several actions taken together to have gone,
from one possibility, given what the SUT answered.

The actions are tried one at a time, in every order. An order is dropped at
the first action whose result under the rules is not what the SUT handed back
for it, or whose announcements are not the next ones the SUT made. Orders
that arrive at the same world with the same actions to come are followed
once. So the work grows with how many orders the SUT's answer leaves open,
not with how many there are. -/
def Rulebook.waysTogether (book : Rulebook World Action Returned Announced)
    (possibility : Possibility World) (step : Step Action) (answer : Json)
    (budget : Nat := 3000) : Except String (List (Possibility World)) := do
  let performed ← answer.getObjVal? "performedTogether"
  let actualReturned ← (← performed.getObjVal? "returned").getArr?
  if actualReturned.size != step.actions.length then
    throw s!"{actualReturned.size} things handed back for {step.actions.length} actions"
  let actualAnnounced := (performed.getObjValD "announced").getArr?.toOption
  let observers := book.observers.filter fun observer => step.thorough || !observer.slow
  let mut todo : List (Partway World) :=
    [{ world := possibility.world, names := possibility.names,
       remaining := List.range step.actions.length, handedBack := [], announced := [] }]
  let mut seen : Array (Partway World) := #[]
  let mut found : List (Possibility World) := []
  let mut looked := 0
  while true do
    let state :: rest := todo | break
    todo := rest
    if state.remaining.isEmpty then
      let returned := Json.arr ((List.range step.actions.length).map fun place =>
        (state.handedBack.lookup place).getD Json.null).toArray
      let sightings := observers.map fun observer => (observer.name, observer.sees state.world)
      match ← checkAnswer state.names returned (Json.arr state.announced.toArray) sightings answer
          "performedTogether" with
      | (learned, none) =>
        let arrived : Possibility World := { world := state.world, names := learned }
        if !found.any arrived.same then found := found ++ [arrived]
      | (_, some _) => pure ()
      continue
    if seen.any fun other =>
        other.remaining == state.remaining && other.announced.length == state.announced.length
          && other.world == state.world && sameNames other.names state.names then
      continue
    seen := seen.push state
    looked := looked + 1
    if looked > budget then
      throw (s!"what the SUT answered leaves more than {budget} ways the steps taken together " ++
        "could have gone: take fewer together")
    -- When nothing still to come changes the world or announces anything, the
    -- order no longer matters: each either hands back what the SUT shows or
    -- never will.
    let rest := state.remaining.filterMap fun place =>
      step.actions[place]?.map fun action => (place, book.perform state.world action)
    if rest.all fun (_, outcome) => outcome.world == state.world && outcome.announced.isEmpty then
      let mut names := state.names
      let mut handedBack := state.handedBack
      let mut fits := true
      for (place, outcome) in rest do
        let some actual := actualReturned[place]? | continue
        let expected := toJson outcome.returned
        let (more, settled) := settle names expected actual
        names := more
        handedBack := (place, expected) :: handedBack
        if !sameJson settled actual then fits := false
      if fits then
        todo := { state with names := names, remaining := [], handedBack := handedBack } :: todo
      continue
    for place in state.remaining do
      let some action := step.actions[place]? | continue
      let some actual := actualReturned[place]? | continue
      let outcome := book.perform state.world action
      let expected := toJson outcome.returned
      let (learned, settled) := settle state.names expected actual
      if !sameJson settled actual then continue
      -- What it announces has to be what the SUT announced next.
      let mut names := learned
      let mut fits := true
      let mut position := state.announced.length
      if let some known := actualAnnounced then
        for item in outcome.announced do
          match known[position]? with
          | none => fits := false
          | some actualItem =>
            let (more, settledItem) := settle names (toJson item) actualItem
            names := more
            if !sameJson settledItem actualItem then fits := false
          position := position + 1
      if !fits then continue
      todo := { world := outcome.world, names := names,
                remaining := state.remaining.erase place,
                handedBack := (place, expected) :: state.handedBack,
                announced := state.announced ++ outcome.announced.map toJson } :: todo
  return found

/-- Run one script from a fresh start. `run` is the text that sets this run
apart from every other. Returns how many steps were carried out, and the
failure if there was one. -/
def Rulebook.runScript (book : Rulebook World Action Returned Announced) (driver : Driver)
    (script : Script Action) (run : String) : IO (Nat × Option Failure) := do
  let started ← driver.ask (toJson (Request.start script.name run : Request Action))
  if !sameJson started (Json.str "started") then
    throw (IO.userError s!"expected \"started\" from the driver, got {started.compress}")
  let mut possibilities : List (Possibility World) := [{ world := book.start, names := [] }]
  let mut count := 0
  for step in script.steps do
    count := count + 1
    let several := step.actions.length > 1
    let asWritten := List.range step.actions.length
    -- What to ask does not depend on the order, only on the names learned.
    let requests := (possibilities.map fun possibility =>
      (possibility.names.fill Names.neverNamed (book.foresee possibility step asWritten).1).compress).eraseDups
    let [request] := requests
      | throw (IO.userError (
          s!"\"{script.name}\", step {count}: the step names something whose name depends on " ++
          "which of the steps taken together came first, so there is no one thing to ask of the SUT"))
    let .ok request := Json.parse request
      | throw (IO.userError "the request could not be written")
    let answer ← driver.ask request
    let wrongShape (problem : String) : IO.Error :=
      IO.userError s!"the driver's answer has the wrong shape ({problem}): {answer.compress}"
    let mut standing : List (Possibility World) := []
    let mut firstMismatch : Option Mismatch := none
    for possibility in possibilities do
      if several then
        match book.waysTogether possibility step answer with
        | .error problem => throw (wrongShape problem)
        | .ok ways =>
          for way in ways do
            if !standing.any way.same then standing := standing ++ [way]
      -- The rules' answer for one action, or for several in the order they
      -- are written: what a failure is reported against.
      let (_, returned, announced, world) := book.foresee possibility step asWritten
      let sightings := (book.observers.filter fun observer => step.thorough || !observer.slow).map
        fun observer => (observer.name, observer.sees world)
      let key := if several then "performedTogether" else "performed"
      match checkAnswer possibility.names returned announced sightings answer key with
      | .error problem => throw (wrongShape problem)
      | .ok (_, some mismatch) =>
        if firstMismatch.isNone then firstMismatch := some mismatch
      | .ok (learned, none) =>
        let way : Possibility World := { world := world, names := learned }
        if !several && !standing.any way.same then standing := standing ++ [way]
    if standing.isEmpty then
      let some mismatch := firstMismatch
        | throw (IO.userError "there is nothing the rules allow at this step")
      return (count, some { script := script.name, run := run, step := count,
                            steps := script.steps.length,
                            action := book.describeStep step,
                            mismatch := mismatch, together := several })
    if standing.length > 2000 then
      throw (IO.userError (
        s!"\"{script.name}\", step {count}: more than 2000 ways things may stand now, each as " ++
        "good as the others: take fewer steps together"))
    possibilities := standing
  return (count, none)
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
