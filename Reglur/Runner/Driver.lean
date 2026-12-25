import Reglur.Definition
import Reglur.Wire

/-! Start, supervise and stop a driver. Deadlines use the monotonic clock. -/

namespace Reglur

open Lean

/-- Real-time limits in milliseconds, independent of the rulebook's own clock. -/
structure Limits where
  /-- The longest one step may take to answer, in milliseconds. -/
  step : Nat := 60000
  /-- The longest one scenario may take, in milliseconds. -/
  scenario : Nat := 600000
  /-- When the whole run has to be over, as `IO.monoMsNow` counts, if ever. -/
  runBy : Option Nat := none
  /-- Extra time for the driver to report a timeout. -/
  grace : Nat := 1500
deriving ToJson

structure Deadline where
  due : Nat
  why : String

/--
A separate process for the system under test. A dedicated watcher can
stop the process even while the runner is blocked on a pipe.
-/
structure Driver where
  toDriver : IO.FS.Handle
  fromDriver : IO.FS.Handle
  tryWait : IO (Option UInt32)
  stop : IO Unit
  awaiting : IO.Ref (Option Deadline)
  finished : IO.Ref Bool

def Driver.watch (driver : Driver) : IO Unit := do
  while !(← driver.finished.get) do
    let now ← IO.monoMsNow
    let expired ←
      driver.awaiting.modifyGet fun pending =>
        if pending.any (·.due < now) then (true, none) else (false, pending)
    if expired then
      try driver.stop catch _ => pure ()
      return
    IO.sleep 20

def driverCommand (command : String) : IO String := do
  if System.Platform.isWindows && (command.contains '/' || command.contains '\\') then
    let path := System.FilePath.mk command
    return ((← IO.currentDir) / path).normalize.toString
  return command

def Driver.launch (command : String) (arguments : Array String) : IO Driver := do
  let child ←
    IO.Process.spawn {
      cmd := ← driverCommand command
      args := arguments
      stdin := .piped
      stdout := .piped
      stderr := .inherit
    }
  let driver : Driver := {
    toDriver := child.stdin
    fromDriver := child.stdout
    tryWait := child.tryWait
    stop := child.kill
    awaiting := ← IO.mkRef none
    finished := ← IO.mkRef false
  }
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

/--
Keep the watcher active during the write as well as the wait. An exit
after the deadline is a failure even if the driver returned zero.
-/
def Driver.shutdown (driver : Driver) : IO Unit := do
  let due := (← IO.monoMsNow) + shutdownMs
  let why := s!"the driver did not exit within {shutdownMs} ms of stop"
  driver.awaiting.set (some ⟨due, why⟩)
  try
    try
      driver.tell (.str "stop")
    catch problem =>
      if (← IO.monoMsNow) > due then throw (IO.userError why)
      throw (IO.userError s!"could not send stop to the driver: {problem}")
    let some status ← driver.exitBy due
      | throw (IO.userError why)
    driver.awaiting.set none
    driver.finished.set true
    if status != 0 then throw (IO.userError s!"the driver exited with status {status} after stop")
  catch problem =>
    unless ← driver.finished.get do
      driver.dismiss
    throw problem

/--
Ask the driver something and wait for its answer, but not past the
deadline. Gives the answer, or why there is none: then the driver has stopped
or been stopped, and cannot be asked anything more.
-/
def Driver.ask (driver : Driver) (request : Json) (deadline : Deadline)
    : IO (Except String Json) := do
  driver.awaiting.set (some deadline)
  let line ←
    try
      driver.tell request
      driver.fromDriver.getLine
    catch _ =>
      pure ""
  let received ← IO.monoMsNow
  let pending ← driver.awaiting.swap none
  if pending.isNone || received > deadline.due then return .error deadline.why
  if line.isEmpty then return .error "the driver stopped without answering"
  match Json.parse line with
  | .ok reply => return .ok reply
  | .error problem =>
    throw (IO.userError s!"the driver's answer is not JSON ({problem}): {line.trimAscii}")

def checkGreeting (fingerprint : Option String) (reply : Json) : Except String Unit := do
  let hello ←
    reply.getObjVal? "hello"
      |>.mapError fun _ => s!"expected a greeting from the driver, got {reply.compress}"
  let theirProtocol := hello.getObjValD "protocol"
  if ! sameJson theirProtocol (toJson protocol) then
    throw s!"the driver speaks version {theirProtocol.compress} of the protocol, and this runner \
      version {protocol}"
  let theirs := hello.getObjValD "fingerprint"
  if fingerprint.isSome && !theirs.isNull && ! sameJson (toJson fingerprint) theirs then
    throw
      (s!"the driver was built from another vocabulary (its fingerprint is {theirs.compress}, "
        ++ s!"the rulebook's is {(toJson fingerprint).compress}): write the vocabulary out again \
          and rebuild the driver")

/--
Greet a driver that has just been launched, and refuse it if it speaks
another version of the conversation or was built from another vocabulary.
-/
def Driver.greet (driver : Driver) (fingerprint : Option String) (limits : Limits := {})
    : IO Unit := do
  let ours :=
    match fingerprint with
    | some fingerprint => Json.str fingerprint
    | none => Json.null
  let asked ←
    driver.ask (Json.mkObj [("hello", Json.mkObj [("protocol", protocol), ("fingerprint", ours)])])
      {
        due := (← IO.monoMsNow) + limits.step
        why := s!"the driver did not greet within {limits.step / 1000} seconds"
      }
  let reply ←
    match asked with
    | .ok reply => pure reply
    | .error why => throw (IO.userError why)
  if let .error why := checkGreeting fingerprint reply then throw (IO.userError why)

def Driver.connect
    (command : String) (arguments : Array String) (fingerprint : Option String) (limits : Limits)
    : IO Driver := do
  let driver ← Driver.launch command arguments
  try
    driver.greet fingerprint limits
    return driver
  catch problem =>
    driver.dismiss
    throw problem

/-- The soonest of the limits that apply to an answer asked for now. -/
def Limits.deadline (limits : Limits) (now scenarioBy : Nat) : Deadline :=
  let step : Deadline := {
    due := now + limits.step
    why := s!"no answer within {limits.step / 1000} seconds, so the driver was stopped"
  }
  let scenario : Deadline := {
    due := scenarioBy
    why :=
      s!"the scenario took longer than {limits.scenario / 1000} seconds, so the driver was stopped"
  }
  let soonest := if scenario.due < step.due then scenario else step
  match limits.runBy with
  | some runBy =>
    if runBy < soonest.due then {
      due := runBy
      why := "the run took longer than it was given, so the driver was stopped"
    }
    else
      soonest
  | none => soonest

/--
Tell the driver how long it has, in milliseconds, so that it can pass the
limit on to the SUT and give up in good order.
-/
def withBudget (request : Json) (milliseconds : Nat) : Json :=
  match request with
  | .obj parts =>
    match parts.toList with
    | [(name, .obj inside)] =>
      Json.mkObj [(name, Json.mkObj (inside.toList ++ [("within", toJson milliseconds)]))]
    | _ => request
  | _ => request

def Driver.askWithin (driver : Driver) (limits : Limits) (scenarioBy : Nat) (request : Json)
    : IO (Except String Json) := do
  let now ← IO.monoMsNow
  let deadline := limits.deadline now scenarioBy
  let budget := deadline.due - now
  let replyBy := { deadline with due := deadline.due + limits.grace }
  driver.ask (withBudget request budget) replyBy

end Reglur
