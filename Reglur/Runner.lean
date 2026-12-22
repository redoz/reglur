import Reglur.Definition
import Reglur.Wire

/-!
# Running scripts against the system under test

The runner works through each script. At every step it asks the rulebook what
should happen, asks the driver what did happen, and compares.
-/

namespace Reglur

open Lean

/-- How long the runner is willing to wait, in real time. This is patience,
not rulebook time: a rulebook's own clock is moved by its actions. -/
structure Limits where
  /-- The longest one step may take to answer, in milliseconds. -/
  step : Nat := 60000
  /-- The longest one scenario may take, in milliseconds. -/
  scenario : Nat := 600000
  /-- When the whole run has to be over, as `IO.monoMsNow` counts, if ever. -/
  runBy : Option Nat := none
  /-- How much longer than a limit the driver is given to give up by itself
  before it is stopped, in milliseconds. -/
  grace : Nat := 1500

/-- A moment by which something has to have happened, and what to say if it
has not. -/
structure Deadline where
  due : Nat
  why : String

/-- A running driver: a separate program that carries out actions on the real
system under test (SUT) and reports what it sees.

A driver that is blocked inside the SUT cannot be interrupted, only stopped.
So each driver has a watcher beside it, which stops the driver's program when
the answer the runner is waiting for is overdue. The read that was waiting
then ends, and the runner knows why. -/
structure Driver where
  toDriver   : IO.FS.Handle
  fromDriver : IO.FS.Handle
  tryWait    : IO (Option UInt32)
  stop       : IO Unit
  /-- The answer being waited for now, if any, and when it is overdue. -/
  awaiting   : IO.Ref (Option Deadline)
  /-- Set when the driver is no longer needed, so the watcher can go. -/
  finished   : IO.Ref Bool

/-- Stop the driver once the answer the runner is waiting for is overdue. -/
partial def Driver.watch (driver : Driver) : IO Unit := do
  if ← driver.finished.get then return
  let now ← IO.monoMsNow
  let expired ← driver.awaiting.modifyGet fun pending =>
    if pending.any (·.due < now) then (pending, none) else (none, pending)
  if expired.isSome then
    try driver.stop catch _ => pure ()
    return
  IO.sleep 20
  driver.watch

def Driver.launch (command : String) (arguments : Array String) : IO Driver := do
  let child ← IO.Process.spawn
    { cmd := command, args := arguments, stdin := .piped, stdout := .piped, stderr := .inherit }
  let driver : Driver :=
    { toDriver := child.stdin, fromDriver := child.stdout, tryWait := child.tryWait, stop := child.kill,
      awaiting := ← IO.mkRef none, finished := ← IO.mkRef false }
  let _ ← IO.asTask (prio := .dedicated) driver.watch
  return driver

def Driver.tell (driver : Driver) (request : Json) : IO Unit := do
  driver.toDriver.putStrLn request.compress
  driver.toDriver.flush

private def shutdownMs : Nat := 1500

private def Driver.exitBy (driver : Driver) (due : Nat) : IO (Option UInt32) := do
  repeat
    let status ← driver.tryWait
    let now ← IO.monoMsNow
    if now > due then return none
    if status.isSome then return status
    IO.sleep 10
  return none

/-- Failed conversations cannot accept another request, including stop. -/
def Driver.dismiss (driver : Driver) : IO Unit := do
  driver.awaiting.set none
  driver.finished.set true
  try driver.stop catch _ => pure ()
  try discard <| driver.exitBy ((← IO.monoMsNow) + shutdownMs) catch _ => pure ()

/-- Keep the watcher active during the write as well as the wait. An exit
    after the deadline is a failure even if the driver returned zero. -/
def Driver.shutdown (driver : Driver) : IO Unit := do
  let due := (← IO.monoMsNow) + shutdownMs
  let why := s!"the driver did not exit within {shutdownMs} ms of stop"
  driver.awaiting.set (some ⟨due, why⟩)
  try
    try driver.tell (.str "stop")
    catch problem =>
      if (← IO.monoMsNow) > due then throw (IO.userError why)
      throw (IO.userError s!"could not send stop to the driver: {problem}")
    let some status ← driver.exitBy due | throw (IO.userError why)
    driver.awaiting.set none
    driver.finished.set true
    if status != 0 then throw (IO.userError s!"the driver exited with status {status} after stop")
  catch problem =>
    unless ← driver.finished.get do driver.dismiss
    throw problem

/-- Ask the driver something and wait for its answer, but not past the
deadline. Gives the answer, or why there is none: then the driver has stopped
or been stopped, and cannot be asked anything more. -/
def Driver.ask (driver : Driver) (request : Json) (deadline : Deadline) :
    IO (Except String Json) := do
  driver.awaiting.set (some deadline)
  let line ← try
      driver.tell request
      driver.fromDriver.getLine
    catch _ => pure ""
  let received ← IO.monoMsNow
  let pending ← driver.awaiting.swap none
  if pending.isNone || received > deadline.due then return .error deadline.why
  if line.isEmpty then return .error "the driver stopped without answering"
  match Json.parse line with
  | .ok reply => return .ok reply
  | .error problem =>
    throw (IO.userError s!"the driver's answer is not JSON ({problem}): {line.trimAscii}")

def checkGreeting (fingerprint : Option String) (reply : Json) : Except String Unit := do
  let hello ← reply.getObjVal? "hello" |>.mapError fun _ =>
    s!"expected a greeting from the driver, got {reply.compress}"
  let theirProtocol := hello.getObjValD "protocol"
  if !sameJson theirProtocol (toJson protocol) then
    throw s!"the driver speaks version {theirProtocol.compress} of the protocol, and this runner version {protocol}"
  let theirs := hello.getObjValD "fingerprint"
  if fingerprint.isSome && !theirs.isNull && !sameJson (toJson fingerprint) theirs then
    throw (s!"the driver was built from another vocabulary (its fingerprint is {theirs.compress}, " ++
      s!"the rulebook's is {(toJson fingerprint).compress}): write the vocabulary out again and rebuild the driver")

/-- Greet a driver that has just been launched, and refuse it if it speaks
another version of the conversation or was built from another vocabulary. -/
def Driver.greet (driver : Driver) (fingerprint : Option String) (limits : Limits := {}) :
    IO Unit := do
  let ours := match fingerprint with
    | some fingerprint => Json.str fingerprint
    | none => Json.null
  let asked ← driver.ask
    (Json.mkObj [("hello", Json.mkObj [("protocol", protocol), ("fingerprint", ours)])])
    { due := (← IO.monoMsNow) + limits.step,
      why := s!"the driver did not greet within {limits.step / 1000} seconds" }
  let reply ← match asked with
    | .ok reply => pure reply
    | .error why => throw (IO.userError why)
  if let .error why := checkGreeting fingerprint reply then throw (IO.userError why)

def Driver.connect (command : String) (arguments : Array String) (fingerprint : Option String)
    (limits : Limits) : IO Driver := do
  let driver ← Driver.launch command arguments
  try
    driver.greet fingerprint limits
    return driver
  catch problem =>
    driver.dismiss
    throw problem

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
def settle (names : Names) (expected actual : Json) : Names × Option Json :=
  let names := names.learn expected actual
  (names, names.fill? (fun _ _ => none) expected)

structure DriverReport where
  returned : Json
  announced : Json
  sightings : List (String × Json)

/-- Validate the envelope before comparing values or applying outside laws. -/
def readReport (expected : List String) (answer : Json) (key : String)
    (groupSize : Option Nat := none) : Except String DriverReport := do
  let performed ← answer.getObjVal? key
  let returned ← performed.getObjVal? "returned"
  if let some count := groupSize then
    let responses ← returned.getArr?
    if responses.size != count then throw s!"{responses.size} things handed back for {count} actions"
  let announced := performed.getObjValD "announced"
  unless announced.isNull || announced.getArr?.isOk do throw "expected an array or null for announced"
  let mut reported : List (String × Json) := []
  for sighting in ← (← performed.getObjVal? "sightings").getArr? do
    let observer ← sighting.getObjValAs? String "observer"
    unless expected.contains observer do
      throw s!"a sighting from \"{observer}\", which is not one of the observers expected here"
    if reported.any (·.1 == observer) then throw s!"duplicate sighting from \"{observer}\""
    reported := (observer, ← sighting.getObjVal? "view") :: reported
  for observer in expected do
    unless reported.any (·.1 == observer) do throw s!"no sighting from \"{observer}\""
  return ⟨returned, announced, reported.reverse⟩

def compareReport (names : Names) (returned announced : Json) (sightings : List (String × Json))
    (report : DriverReport) : Except String (Names × Option Mismatch) := do
  let ⟨actualReturned, actualAnnounced, reported⟩ := report
  let (names, response) := settle names returned actualReturned
  if !response.any (sameJson actualReturned) then
    return (names, some { what := "what it handed back", observer := none,
                          expected := response.getD (names.fill Names.yetToBeNamed returned), actual := actualReturned })
  let (names, notices) := settle names announced actualAnnounced
  if !actualAnnounced.isNull && !notices.any (sameJson actualAnnounced) then
    return (names, some { what := "what it announced", observer := none,
                          expected := notices.getD (names.fill Names.yetToBeNamed announced), actual := actualAnnounced })
  let mut names := names
  for (observer, expected) in sightings do
    match reported.lookup observer with
    | none => throw s!"no sighting from \"{observer}\""
    | some actual =>
      let (learned, resolved) := settle names expected actual
      names := learned
      let some expected := resolved | return (names, some {
        what := observer, observer := some observer,
        expected := names.fill Names.yetToBeNamed expected, actual })
      if let some mismatch := difference observer expected actual then
        return (names, some mismatch)
  return (names, none)

/-- Return the names learned on the way and the first disagreement, if any. -/
def checkAnswer (names : Names) (returned announced : Json) (sightings : List (String × Json))
    (answer : Json) (key : String := "performed") : Except String (Names × Option Mismatch) := do
  let groupSize := if key == "performedTogether" then returned.getArr?.toOption.map (·.size) else none
  compareReport names returned announced sightings (← readReport (sightings.map Prod.fst) answer key groupSize)

variable {Model Action Returned Announced : Type}
variable [BEq Model] [ToJson Action] [ToJson Returned] [ToJson Announced]

/-- One way things may stand, as far as the runner can tell: the model the
rules say there is, and the names learned for its handles. After steps taken
together there can be more than one, until what the SUT shows rules some out. -/
structure Possibility (Model : Type) where
  model : Model
  names : Names

/-- What the rules say one step gives, from one possibility, with the actions
of the step taken in the given order: the request to send, what should be
handed back and announced, and the model that leaves. -/
def Rulebook.foresee (book : Rulebook Model Action Returned Announced)
    (possibility : Possibility Model) (step : Step Action) (order : List Nat)
    (run : String := "") : Json × Json × Json × Model :=
  -- Own names go out, and are expected back, marked with the run's text.
  let marked : Json × Json × Json × Model → Json × Json × Json × Model :=
    fun (request, returned, announced, model) =>
      (markOwnNames run request, markOwnNames run returned, markOwnNames run announced, model)
  marked <| match step.actions with
  | [action] =>
    let outcome := book.perform possibility.model action
    (toJson (Request.perform action step.thorough), toJson outcome.returned,
     toJson outcome.announced, outcome.model)
  | actions =>
    let (model, handedBack, announced) := order.foldl
      (fun (model, handedBack, announced) place =>
        match actions[place]? with
        | some action =>
          let outcome := book.perform model action
          (outcome.model, (place, toJson outcome.returned) :: handedBack,
           announced ++ outcome.announced.map toJson)
        | none => (model, handedBack, announced))
      (possibility.model, [], [])
    let inListedOrder := (List.range actions.length).map fun place =>
      (handedBack.lookup place).getD Json.null
    (toJson (Request.together actions step.thorough), Json.arr inListedOrder.toArray,
     Json.arr announced.toArray, model)

/-- How a step reads in a report. -/
def Rulebook.describeStep (book : Rulebook Model Action Returned Announced) (step : Step Action) :
    String :=
  let each := step.actions.map fun action =>
    let text := (book.title action).getD (shown action)
    match book.stepKind action with
    | .fixture => "setup: " ++ text
    | .event => if step.actions.length > 1 then "event: " ++ text else text
    | .action => text
  match each with
  | [one] => one
  | several => "together: " ++ " | ".intercalate several

/-- Whether two sets of learned names say the same. -/
def sameNames (a b : Names) : Bool := a.length == b.length && a.all b.contains

def Possibility.same (a b : Possibility Model) : Bool :=
  a.model == b.model && sameNames a.names b.names

/-- Part of the way through steps taken together, while looking for the orders
the rules allow. -/
structure Partway (Model : Type) where
  model      : Model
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
that arrive at the same model with the same actions to come are followed
once. So the work grows with how many orders the SUT's answer leaves open,
not with how many there are. -/
def Rulebook.waysTogether (book : Rulebook Model Action Returned Announced)
    (possibility : Possibility Model) (step : Step Action) (answer : Json)
    (run : String := "") (budget : Nat := 3000) : Except String (List (Possibility Model)) := do
  let written {α : Type} [ToJson α] (value : α) : Json := markOwnNames run (toJson value)
  let performed ← answer.getObjVal? "performedTogether"
  let actualReturned ← (← performed.getObjVal? "returned").getArr?
  if actualReturned.size != step.actions.length then
    throw s!"{actualReturned.size} things handed back for {step.actions.length} actions"
  let actualAnnounced := (performed.getObjValD "announced").getArr?.toOption
  let observers := book.observers.filter fun observer => step.thorough || !observer.slow
  let mut todo : List (Partway Model) :=
    [{ model := possibility.model, names := possibility.names,
       remaining := List.range step.actions.length, handedBack := [], announced := [] }]
  let mut seen : Array (Partway Model) := #[]
  let mut found : List (Possibility Model) := []
  let mut looked := 0
  while true do
    let state :: rest := todo | break
    todo := rest
    if state.remaining.isEmpty then
      let returned := Json.arr ((List.range step.actions.length).map fun place =>
        (state.handedBack.lookup place).getD Json.null).toArray
      let sightings := observers.map fun observer =>
        (observer.name, markOwnNames run (observer.sees state.model))
      match ← checkAnswer state.names returned (Json.arr state.announced.toArray) sightings answer
          "performedTogether" with
      | (learned, none) =>
        let arrived : Possibility Model := { model := state.model, names := learned }
        if !found.any arrived.same then found := found ++ [arrived]
      | (_, some _) => pure ()
      continue
    if seen.any fun other =>
        other.remaining == state.remaining && other.announced.length == state.announced.length
          && other.model == state.model && sameNames other.names state.names then
      continue
    seen := seen.push state
    looked := looked + 1
    if looked > budget then
      throw (s!"what the SUT answered leaves more than {budget} ways the steps taken together " ++
        "could have gone: take fewer together")
    -- When nothing still to come changes the model or announces anything, the
    -- order no longer matters: each either hands back what the SUT shows or
    -- never will.
    let rest := state.remaining.filterMap fun place =>
      step.actions[place]?.map fun action => (place, book.perform state.model action)
    if rest.all fun (_, outcome) => outcome.model == state.model && outcome.announced.isEmpty then
      let mut names := state.names
      let mut handedBack := state.handedBack
      let mut fits := true
      for (place, outcome) in rest do
        let some actual := actualReturned[place]? | continue
        let expected := written outcome.returned
        let (more, settled) := settle names expected actual
        names := more
        handedBack := (place, expected) :: handedBack
        if !settled.any (sameJson actual) then fits := false
      if fits then
        todo := { state with names := names, remaining := [], handedBack := handedBack } :: todo
      continue
    for place in state.remaining do
      let some action := step.actions[place]? | continue
      let some actual := actualReturned[place]? | continue
      let outcome := book.perform state.model action
      let expected := written outcome.returned
      let (learned, settled) := settle state.names expected actual
      if !settled.any (sameJson actual) then continue
      -- What it announces has to be what the SUT announced next.
      let mut names := learned
      let mut fits := true
      let mut position := state.announced.length
      if let some known := actualAnnounced then
        for item in outcome.announced do
          match known[position]? with
          | none => fits := false
          | some actualItem =>
            let (more, settledItem) := settle names (written item) actualItem
            names := more
            if !settledItem.any (sameJson actualItem) then fits := false
          position := position + 1
      if !fits then continue
      todo := { model := outcome.model, names := names,
                remaining := state.remaining.erase place,
                handedBack := (place, expected) :: state.handedBack,
                announced := state.announced ++ outcome.announced.map written } :: todo
  return found

/-- A scenario that could not be finished: not because the SUT did something
the rules do not allow, but because no answer came in time, or the driver
stopped. It says nothing about the rules either way. -/
structure CutShort where
  script : String
  run    : String
  step   : Nat      -- 0 when it never got started
  steps  : Nat
  action : String
  why    : String

def CutShort.describe (cut : CutShort) : String :=
  let place := if cut.step == 0 then "      at the start"
    else s!"      step {cut.step} of {cut.steps}: {cut.action}"
  s!"CUT SHORT  {cut.script}   (run {cut.run})\n{place}\n      {cut.why}"

/-- How one script ended. -/
inductive Ending where
  | passed
  | failed (failure : Failure)
  | cutShort (cut : CutShort)

/-- The soonest of the limits that apply to an answer asked for now. -/
def Limits.deadline (limits : Limits) (now scenarioBy : Nat) : Deadline :=
  let step : Deadline :=
    { due := now + limits.step,
      why := s!"no answer within {limits.step / 1000} seconds, so the driver was stopped" }
  let scenario : Deadline :=
    { due := scenarioBy,
      why := s!"the scenario took longer than {limits.scenario / 1000} seconds, so the driver was stopped" }
  let soonest := if scenario.due < step.due then scenario else step
  match limits.runBy with
  | some runBy =>
    if runBy < soonest.due then
      { due := runBy, why := "the run took longer than it was given, so the driver was stopped" }
    else soonest
  | none => soonest

/-- Tell the driver how long it has, in milliseconds, so that it can pass the
limit on to the SUT and give up in good order. -/
def withBudget (request : Json) (milliseconds : Nat) : Json :=
  match request with
  | .obj parts =>
    match parts.toList with
    | [(name, .obj inside)] =>
      Json.mkObj [(name, Json.mkObj (inside.toList ++ [("within", toJson milliseconds)]))]
    | _ => request
  | _ => request

/-- Run one script from a fresh start. `run` is the text that sets this run
apart from every other. Returns how many steps were carried out, and how it
ended. -/
def Rulebook.runScript (book : Rulebook Model Action Returned Announced) (driver : Driver)
    (script : Script Action) (run : String) (limits : Limits := {})
    (reached : Option (IO.Ref (Array (Nat × String))) := none) : IO (Nat × Ending) := do
  let scenarioBy := (← IO.monoMsNow) + limits.scenario
  let cut (step : Nat) (action why : String) : Ending :=
    .cutShort { script := script.name, run := run, step := step, steps := script.steps.length,
                action := action, why := why }
  -- Ask, giving the driver its budget and a little longer than that to answer.
  let ask (request : Json) : IO (Except String Json) := do
    let now ← IO.monoMsNow
    let deadline := limits.deadline now scenarioBy
    driver.ask (withBudget request (deadline.due - now)) { deadline with due := deadline.due + limits.grace }
  let started ← match ← ask (toJson (Request.start script.name run : Request Action)) with
    | .ok started => pure started
    | .error why => return (0, cut 0 "" why)
  if !sameJson started (Json.str "started") then
    throw (IO.userError s!"expected \"started\" from the driver, got {started.compress}")
  let mut possibilities : List (Possibility Model) := [{ model := book.start, names := [] }]
  let mut count := 0
  for step in script.steps do
    count := count + 1
    let several := step.actions.length > 1
    let asWritten := List.range step.actions.length
    -- What to ask does not depend on the order, only on the names learned.
    let requests := (possibilities.map fun possibility =>
      (possibility.names.fill Names.neverNamed (book.foresee possibility step asWritten run).1).compress).eraseDups
    let [request] := requests
      | throw (IO.userError (
          s!"\"{script.name}\", step {count}: the step names something whose name depends on " ++
          "which of the steps taken together came first, so there is no one thing to ask of the SUT"))
    let .ok request := Json.parse request
      | throw (IO.userError "the request could not be written")
    let answer ← match ← ask request with
      | .ok answer => pure answer
      | .error why => return (count, cut count (book.describeStep step) why)
    -- A driver whose SUT carries probes says which places in its code were
    -- reached for the first time. Each is noted with the step that reached it.
    if let some reached := reached.filter (fun _ => !step.actions.any book.isFixture) then
      let performed := answer.getObjValD (if several then "performedTogether" else "performed")
      for place in (performed.getObjValD "reached").getArr?.toOption.getD #[] do
        if let .str place := place then reached.modify (·.push (count, place))
    let wrongShape (problem : String) : IO.Error :=
      IO.userError s!"the driver's answer has the wrong shape ({problem}): {answer.compress}"
    let mut standing : List (Possibility Model) := []
    let mut firstMismatch : Option Mismatch := none
    for possibility in possibilities do
      if several then
        match book.waysTogether possibility step answer run with
        | .error problem => throw (wrongShape problem)
        | .ok ways =>
          for way in ways do
            if !standing.any way.same then standing := standing ++ [way]
      -- The rules' answer for one action, or for several in the order they
      -- are written: what a failure is reported against.
      let (_, returned, announced, model) := book.foresee possibility step asWritten run
      let sightings := (book.observers.filter fun observer => step.thorough || !observer.slow).map
        fun observer => (observer.name, markOwnNames run (observer.sees model))
      let key := if several then "performedTogether" else "performed"
      match checkAnswer possibility.names returned announced sightings answer key with
      | .error problem => throw (wrongShape problem)
      | .ok (_, some mismatch) =>
        if firstMismatch.isNone then firstMismatch := some mismatch
      | .ok (learned, none) =>
        let way : Possibility Model := { model := model, names := learned }
        if !several && !standing.any way.same then standing := standing ++ [way]
    if standing.isEmpty then
      let some mismatch := firstMismatch
        | throw (IO.userError "there is nothing the rules allow at this step")
      return (count, .failed { script := script.name, run := run, step := count,
                               steps := script.steps.length,
                               action := book.describeStep step,
                               mismatch := mismatch, together := several })
    if standing.length > 2000 then
      throw (IO.userError (
        s!"\"{script.name}\", step {count}: more than 2000 ways things may stand now, each as " ++
        "good as the others: take fewer steps together"))
    possibilities := standing
  return (count, .passed)
/-- What came of running some scripts with one driver. -/
structure Results where
  passed   : Nat := 0
  steps    : Nat := 0             -- steps actually carried out
  failures : Array Failure := #[]
  cutShort : Array CutShort := #[]
  /-- Scenarios that were never started, because the run was out of time or
  the driver kept stopping. -/
  notRun   : Nat := 0

def Results.merge (a b : Results) : Results :=
  { passed := a.passed + b.passed, steps := a.steps + b.steps,
    failures := a.failures ++ b.failures, cutShort := a.cutShort ++ b.cutShort,
    notRun := a.notRun + b.notRun }

/-- Run the given scripts with one driver at a time, one after another. Each
script comes with the text that sets its run apart.

A scenario that is cut short leaves its driver stopped, so the next scenario
gets a new one. After three in a row the rest are left: something is wrong
that more scenarios will not get past. -/
def Rulebook.runAll (book : Rulebook Model Action Returned Announced)
    (command : String) (arguments : Array String) (scripts : List (Script Action × String))
    (limits : Limits := {}) : IO Results := do
  let mut results : Results := {}
  let mut current : Option Driver := none
  let mut cutInARow := 0
  for (script, run) in scripts do
    let now ← IO.monoMsNow
    let outOfTime := match limits.runBy with
      | some runBy => now > runBy
      | none => false
    if outOfTime || cutInARow >= 3 then
      results := { results with notRun := results.notRun + 1 }
      continue
    let driver ← match current with
      | some driver => pure driver
      | none => Driver.connect command arguments book.fingerprint limits
    current := some driver
    let (steps, ending) ← try runScript book driver script run limits
      catch problem =>
        driver.dismiss
        throw problem
    results := { results with steps := results.steps + steps }
    match ending with
    | .passed =>
      results := { results with passed := results.passed + 1 }
      cutInARow := 0
    | .failed failure =>
      results := { results with failures := results.failures.push failure }
      cutInARow := 0
    | .cutShort cut =>
      results := { results with cutShort := results.cutShort.push cut }
      cutInARow := cutInARow + 1
      driver.dismiss
      current := none
  if let some driver := current then driver.shutdown
  return results
end Reglur
