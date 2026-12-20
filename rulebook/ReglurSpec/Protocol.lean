import ReglurSpec.Execution

namespace ReglurSpec.Protocol
open Lean

chapter "Talking to a driver" where
  description := "Protocol 2 connects the runner to a separate driver process. Read one JSON value per line on standard input. Write and flush one line on standard output before reading the next request, except for stop. Send diagnostics to standard error. The runner initiates every exchange."

inductive Exchange where
  | hello | start | perform | together

/-- Give the greeting one step limit. No scenario has started yet. An overdue greeting ends the run with status 2. For start, perform and together, send only the remaining budget in within. Input to this rule is the absolute due time in milliseconds. Even if within reaches zero, send the next request of an admitted script. Measure grace from the earliest deadline, not from sending that request. If no reply arrives, terminate the driver, interrupt this script and greet a new process before the next script. Never retry a step whose outcome is unknown. -/
@[rule "Apply the 1500 ms grace period to budgeted requests, never to the greeting"]
def waitLimit (input : Exchange × Nat) (milliseconds : Nat) : Prop :=
  milliseconds = input.2 + match input.1 with
    | .hello => 0
    | .start | .perform | .together => 1500

structure Greeting where
  version : Nat
  fingerprint : Option String

/-- Both sides send {"hello":{"protocol":2,"fingerprint":"abc"}} with their own vocabulary fingerprint. Use null for an unknown fingerprint. A missing fingerprint in a reply also means unknown. -/
@[rule "The runner greets once before starting any scenario. It requires protocol 2 and rejects unequal known fingerprints."]
def compatible (runner : Option String) (driver : Greeting) : Prop :=
  driver.version = 2 ∧
    ∀ ours ∈ runner.toList, ∀ theirs ∈ driver.fingerprint.toList, ours = theirs

instance (runner : Option String) (driver : Greeting) : Decidable (compatible runner driver) := by
  unfold compatible; infer_instance

structure Start where
  scenario : String
  run : String
  milliseconds : Nat

structure Step (α : Type) where
  payload : α
  thorough : Bool
  milliseconds : Nat

structure Expected where
  actionCount : Nat
  observers : List String

/-- For example, {"start":{"scenario":"Refund","run":"r1","within":5000}}. Discard all previous scenario state, including handle bindings. Use the run identifier to distinguish names and logs. In C# Run.Name and Rust Run::name append a hyphen and the identifier. Run.Plain and Run::plain remove one exact trailing copy of that suffix, leaving other text unchanged. -/
@[rule "Start each script afresh and acknowledge it with the JSON string \"started\""]
def start (input : Start) (exchange : Json × Json) : Prop :=
  let ⟨scenario, run, milliseconds⟩ := input
  let (request, reply) := exchange
  request = Json.mkObj [("start", Json.mkObj [("scenario", scenario), ("run", run),
    ("within", toJson milliseconds)])] ∧ reply = .str "started"

/-- Encode a choice without inputs as its name, for example "reset". With inputs, use one key and an object of named fields, for example {"deposit":{"cents":100}}. Structures are objects, lists are arrays and absent optional values are null. -/
@[rule "Send one action as perform. The within field gives the remaining budget in milliseconds. Include slow observers only if thorough is true."]
def perform (step : Step Json) (request : Json) : Prop :=
  let ⟨action, thorough, milliseconds⟩ := step
  request = Json.mkObj [("perform", Json.mkObj [("action", action),
    ("thorough", toJson thorough), ("within", toJson milliseconds)])]

/-- Decode all actions and their inputs before calling the system under test. If any member is malformed, run none. Otherwise launch the actions together. Collect one set of sightings after all actions finish. The order of returned values follows the request, not completion order. -/
@[rule "Send two or more actions as together, with one budget for the group"]
def together (step : Step (List Json)) (request : Json) : Prop :=
  let ⟨actions, thorough, milliseconds⟩ := step
  actions.length ≥ 2 ∧ request = Json.mkObj [("together", Json.mkObj [("actions", toJson actions),
    ("thorough", toJson thorough), ("within", toJson milliseconds)])]

/-- Example: {"performed":{"returned":"ok","announced":[],"sightings":[{"observer":"balance","view":100}]}}. For together use performedTogether and an array of responses. Omit announced or send null only when announcements are unknown. An empty array asserts there were none. Optional reached is an array of probe names for exploration. -/
@[rule "Supply returned and sightings even when no observer is requested. Distinguish an unreadable reply from a readable disagreement."]
def readable (expected : Expected) (reply : Json) : Prop :=
  let body := reply.getObjValD (if expected.actionCount > 1 then "performedTogether" else "performed")
  let notices := body.getObjValD "announced"
  let views := (body.getObjValAs? (List Json) "sightings").toOption
  (body.getObjVal? "returned").isOk ∧
    (expected.actionCount > 1 → (body.getObjValD "returned").getArr?.toOption.map (·.size) = some expected.actionCount) ∧
    (notices.isNull ∨ notices.getArr?.isOk) ∧ views.isSome ∧
    ((views.getD []).map (fun v => (v.getObjValAs? String "observer").toOption)).Perm
      (expected.observers.map some) ∧
    ∀ v ∈ views.getD [], (v.getObjVal? "view").isOk

instance (expected : Expected) (reply : Json) : Decidable (readable expected reply) := by
  unfold readable; infer_instance

/-- A driver can serve several scripts. After a timeout or unexpected end of input, discard that process. A replacement must greet before taking another script. -/
@[rule "On normal shutdown send the JSON string \"stop\". The driver exits without a reply."]
def stop (request : Json) (reply : Option Json) : Prop :=
  request = .str "stop" ∧ reply = none

inductive SessionState where
  | idle | running | ended
deriving DecidableEq

inductive Command where
  | hello | start | perform | together | stop | endOfInput

structure Dispatch where
  before : SessionState
  command : Command
  concurrent : Bool

inductive HostEffect where
  | identify | replace | execute | finish | reject
deriving DecidableEq

@[rule "A greeting identifies the driver without starting or resetting a session. Only start creates a session."]
def dispatch (request : Dispatch) (effect : HostEffect) : Prop :=
  effect = match request.before, request.command with
    | .ended, _ => .finish
    | _, .hello => .identify
    | _, .start => .replace
    | _, .stop | _, .endOfInput => .finish
    | .running, .perform => .execute
    | .running, .together => if request.concurrent then .execute else .reject
    | _, _ => .reject

structure ViewSchedule where
  thorough : Bool
  observers : List (String × Bool)

@[rule "After draining notices, ask regular observers first, then slow observers on a thorough step. Preserve vocabulary order within each group."]
def observationOrder (step : ViewSchedule) (names : List String) : Prop :=
  names = ((step.observers.filter (fun o => !o.2)) ++
    (step.observers.filter (fun o => step.thorough && o.2))).map Prod.fst

structure SessionAction where
  limitMillis : Option Nat
  validAction : Bool

inductive SessionCall where
  | limit (millis : Option Nat)
  | dispatch
deriving DecidableEq

/-- The Rust session adapter takes an action value directly. Deliver the supplied duration, even zero or no limit, before decoding. A malformed payload or unknown action returns Err without calling a driver action, draining notices or asking observers. A valid action follows the usual observation order. This concerns entry to Session::perform, after any transport has read its envelope. -/
@[rule "Tell the Rust driver the limit before decoding. Dispatch only a valid action."]
def sessionCalls (step : SessionAction) (calls : List SessionCall) : Prop :=
  calls = [.limit step.limitMillis] ++ if step.validAction then [.dispatch] else []

inductive StreamInput where
  | blank | stop | eof | readFailure | rejected | reply | writeFailure | flushFailure

inductive StreamResult where
  | next | done | readError | requestError | answerError
deriving DecidableEq

structure StreamEffect where
  write : Bool
  flush : Bool
  result : StreamResult
deriving DecidableEq

@[rule "On a Rust stream, skip blank lines. Write and flush each reply before reading again. Stop at the first failure."]
def streamEffect (input : StreamInput) (effect : StreamEffect) : Prop :=
  effect = match input with
    | .blank => ⟨false, false, .next⟩
    | .stop | .eof => ⟨false, false, .done⟩
    | .readFailure => ⟨false, false, .readError⟩
    | .rejected => ⟨false, false, .requestError⟩
    | .reply => ⟨true, true, .next⟩
    | .writeFailure => ⟨true, false, .answerError⟩
    | .flushFailure => ⟨true, true, .answerError⟩

run_meta do
  addDocStringCore ``streamEffect ("Use the public runtime function reglur_driver::converse<S: Session>(fingerprint: &str, start: impl FnMut(&Run) -> S, requests: impl std::io::BufRead, answers: impl std::io::Write) -> Result<(), String>. Supply a generated session or implement Session directly. The runtime validates the envelope. It passes the action JSON unchanged to the session, which is responsible for interpreting it. Use the same dispatch and session lifetime as on standard streams.\n\n" ++
    "Read UTF-8 lines as with BufRead::lines, including a final line without LF. Trim each line with str::trim before parsing. Invalid UTF-8 is a read error. A blank line requires no request or reply. Write one JSON value followed by LF. The flags mean attempts: finish writing before flushing. On output failure earlier bytes can remain, even part of the current reply. Do not retry the request. Stop and EOF return Ok(()); leave any lines after stop unread in the supplied reader.\n\n" ++
    "Meter uses borrowed in-memory streams and a hand-written session. The last line is outside the conversation.\n\n```rust\n" ++
    (include_str "../cleanroom/drivers/Meter.rs").trimAscii.toString ++ "\n```")

inductive DriverFailure where
  | read (reason : String)
  | reject (request reason : String)
  | panic (request : String) (message : Option String)
  | answer (request reason : String)

/-- Return Err with the failure stage and cause. Include the trimmed request for handling and output errors. Preserve the callback error or I/O message. Catch unwinding panics from the start factory and Session::perform. Identify a panic, preserving a string slice or owned String; report a missing message for other payloads. Normal Rust panic hooks still run. This does not catch aborts or require catching panics in transport code or destructors. The runtime serve(fingerprint, start) uses standard streams, prints the error to standard error and returns ExitCode::FAILURE, or SUCCESS for Ok. -/
@[rule "Identify the failed request when available and distinguish a driver panic from a returned error."]
def streamFailure (failure : DriverFailure)
    (report : StreamResult × Option String × Bool × Option String) : Prop :=
  report = match failure with
    | .read reason => (.readError, none, false, some reason)
    | .reject request reason => (.requestError, some request, false, some reason)
    | .panic request message => (.requestError, some request, true, message)
    | .answer request reason => (.answerError, some request, false, some reason)

run_meta do
  addDocStringCore ``dispatch ("The runner's sending rules and the driver's receiving rules differ. Accept exactly one command per request: the string stop or one object key (hello, start, perform or together) with an object value. Reject extra outer keys even when only one is a command. Ignore unknown fields inside a valid body. Reject an unknown command or malformed request before dispatch. Explain on standard error, send no reply for that request and exit 1. Keep earlier replies. Stop or end of input closes the session and exits 0 without a reply.\n\n" ++
    "Answer every hello object with protocol 2 and the driver's own fingerprint, even for an empty object or a different version or fingerprint. The runner decides compatibility. A host accepts start without a prior hello. Require text scenario and run. Release the previous session before calling the factory again, even for the same run. Close the last session on every exit. The runner times start; the factory receives no budget and the host ignores start.within.\n\n" ++
    "For perform and together require a Boolean thorough. The runner supplies within; the host also accepts omission for no limit. If present require a nonnegative signed 64-bit integer in milliseconds. Zero is an expired budget, not permission to skip the call. A completed step can still reply. The runner enforces the outer timeout. A failure in a callback ends the conversation with status 1, a diagnostic and no partial reply.\n\n" ++
    "In C# schedule cancellation for a positive limit up to 4294967294 milliseconds. For a larger limit still provide a cancellable token but set no local timer. If a cancellation exception escapes after the token expires, report that the driver gave up. In Rust pass the entire duration to limit. The driver must arrange timeouts for blocking calls.\n\n" ++
    "Depot: fill 3, then receive 4 with labels A and B. Return 4 and announce A then B. Both observers see 7 on a thorough step. A quick countStock returns 7 with no notices and just on shelf. After another start it returns 0.\n\n```lean\n" ++
    (include_str "../cleanroom/drivers/Depot.lean").trimAscii.toString ++ "\n```")
  addDocStringCore ``observationOrder ("These are the generated hosts' reporting rules. The runner accepts any order of the required sightings. Invoke fixtures through the same dispatch as actions. Always write announced as an array, even for silence. Collect it once per step before observation. Write one sightings array, using shownAs. A group has one shared session and one final report. The author cannot group fixtures; the C# host dispatches by action name without rechecking that authoring restriction.\n\n" ++
    "C# 15: compile the vocabulary as a .rulebook.json AdditionalFiles item with the driver generator as analyzer and Reglur.Driver as runtime. Here the root namespace is Sample. Return Driver.Serve from Main. Its factory receives a Run (Id and Scenario) and returns a fresh Driver. Dispose an IDisposable session when it ends. During each step expose the protected Cancellation token, shared across the group and observers; reset it afterwards. With no limit use CancellationToken.None. At zero cancel immediately. Pass the token into blocking calls. Start group members together, wait for all, and report the first failure in request order.\n\n```csharp\n" ++
    (include_str "../cleanroom/drivers/Depot.cs").trimAscii.toString ++ "\n```\n\n" ++
    "Rust: use reglur_driver::rulebook!(\"sample.rulebook.json\"); at the library root with the vocabulary relative to the crate manifest. Import the generated items in the binary. Return serve's ExitCode. Its factory borrows a Run with id() and scenario() and returns a fresh Driver implementation. Drop the old one before replacement. The optional trait method fn limit(&mut self, limit: Option<std::time::Duration>) runs before each action, including fixtures, with None for no limit. The default does nothing. Reject together instead of executing a sequence.\n\n```rust\n" ++
    (include_str "../cleanroom/drivers/Depot.rs").trimAscii.toString ++ "\n```")

-- Check the production request encoders against the declarations above.
-- Leave actions opaque: the envelope must preserve any rulebook's payload.
open Reglur

@[evidence "Every start request carries the scenario, run identifier and budget"]
theorem startRequest (scenario run : String) (ms : Nat) :
    start ⟨scenario,run,ms⟩ (withBudget (toJson (Request.start scenario run : Request Json)) ms,
      .str "started") := by
  constructor <;> rfl

@[evidence "Perform preserves the action, observation mode and budget"]
theorem singleRequest (action : Json) (thorough : Bool) (ms : Nat) :
    perform ⟨action,thorough,ms⟩ (withBudget (toJson (Request.perform action thorough)) ms) := by
  rfl

@[evidence "Together preserves the entire list in request order"]
theorem groupRequest (actions : List Json) (thorough : Bool) (ms : Nat) (group : actions.length ≥ 2) :
    together ⟨actions,thorough,ms⟩ (withBudget (toJson (Request.together actions thorough)) ms) :=
  ⟨group, rfl⟩

#guard ([none, some "book"] : List (Option String)).all fun ours =>
  [1, 2, 3].all fun version =>
    [none, some "book", some "other"].all fun theirs =>
      let reply := Json.mkObj [("hello", Json.mkObj [("protocol", toJson version), ("fingerprint", toJson theirs)])]
      (checkGreeting ours reply).isOk == decide (compatible ours ⟨version, theirs⟩)

example : stop (toJson (Request.stop : Request Json)) none := ⟨rfl, rfl⟩

open Execution.Observations

private def agrees (group : Bool) (prediction : Prediction) (report : Report) : Bool :=
  let key := if group then "performedTogether" else "performed"
  let values := fun xs : List String => if group then toJson xs else toJson xs.head?
  let views := report.observations.map fun v =>
    Json.mkObj [("observer", v.observer), ("view", v.value)]
  let body := Json.mkObj [("returned", values report.responses),
    ("announced", toJson report.announcements), ("sightings", toJson views)]
  let expected := prediction.observations.map fun v => (v.observer, Json.str v.value)
  let answer := Json.mkObj [(key, body)]
  let accepted := match checkAnswer [] (values prediction.responses) (toJson prediction.announcements)
      expected answer key with
    | .ok (_, none) => true
    | _ => false
  accepted == agreement.permits prediction report &&
    (readReport (expected.map Prod.fst) answer key (if group then some 2 else none)).isOk ==
      decide (readable ⟨prediction.responses.length, expected.map Prod.fst⟩ answer)

#guard [true, false].all fun group =>
  let a : Observation := ⟨"balance", "100"⟩
  let b : Observation := ⟨"owner", "Jane"⟩
  let responses := if group then ["ok", "refused"] else ["ok"]
  let prediction : Prediction := ⟨responses, ["first", "second"], [a, b]⟩
  [responses, ["refused"]].all fun returned =>
    [none, some [], some ["first", "second"], some ["second", "first"]].all fun notices =>
      [[a,b], [b,a], [a], [a,a,b], [a,b,⟨"extra","x"⟩], [a,⟨"owner","Joe"⟩]].all fun views =>
        agrees group prediction ⟨returned, notices, views⟩

end ReglurSpec.Protocol
