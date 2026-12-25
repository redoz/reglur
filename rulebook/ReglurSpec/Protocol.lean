import ReglurSpec.Execution

namespace ReglurSpec.Protocol
open Lean

chapter "Talking to a driver" where
  description := "Protocol 2 connects the runner to a separate driver process. The runner initiates every exchange. The driver reads one JSON value per line from standard input. For each request except stop, the driver writes one reply line to standard output. It flushes the reply before reading the next request. It sends diagnostics to standard error."

inductive Exchange where
  | hello
  | start
  | perform
  | together

/--
Allow one step limit for the greeting. An overdue greeting stops that worker.
For start, perform and together, send the remaining budget in within, even if it is zero.
Measure grace from the earliest deadline. If no reply arrives by the end of the
grace period, terminate the driver and interrupt the script. Greet a new driver
before the next script. Never retry a step whose outcome is unknown.
-/
@[rule "The runner must apply the 1500 ms grace period only to budgeted requests. The greeting has no grace period."]
def waitLimit (input : Exchange × Nat) (milliseconds : Nat) : Prop :=
  milliseconds
    = input.2 + match input.1 with
      | .hello => 0
      | .start | .perform | .together => 1500

structure Greeting where
  version : Nat
  fingerprint : Option String

/--
Both sides send {"hello":{"protocol":2,"fingerprint":"abc"}} with their own vocabulary fingerprint. Use null for an unknown fingerprint. A missing fingerprint in a reply also means unknown.
-/
@[rule "Before the first scenario, the runner must greet the driver once. The driver must use protocol 2. If both fingerprints are known, they must match."]
def compatible (runner : Option String) (driver : Greeting) : Prop :=
  driver.version = 2 ∧ ∀ ours ∈ runner.toList, ∀ theirs ∈ driver.fingerprint.toList, ours = theirs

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

/--
Example: {"start":{"scenario":"Refund","run":"r1","within":5000}}. Discard all previous scenario state, including handle bindings. Use the run identifier to distinguish names and logs. C# Run.Name and Rust Run::name append a hyphen and the identifier. Run.Plain and Run::plain remove one exact trailing copy of that suffix. They leave all other text unchanged.
-/
@[rule "The driver must start each script with fresh state. It must acknowledge start with the JSON string \"started\"."]
def start (input : Start) (exchange : Json × Json) : Prop :=
  let ⟨scenario, run, milliseconds⟩ := input
  let (request, reply) := exchange
  request
      = Json.mkObj [(
        "start",
        Json.mkObj [
          ("scenario", scenario), ("run", run),
          ("within", toJson milliseconds)
        ]
      )]
    ∧ reply = .str "started"

/--
For a choice without inputs, use its name, for example "reset". For a choice with inputs, use one key and an object of named fields, for example {"deposit":{"cents":100}}. Structures are objects. Lists are arrays. Absent optional values are null. The within field gives the remaining budget in milliseconds.
-/
@[rule "For one action, the runner must send perform. The driver must include slow observers only if thorough is true."]
def perform (step : Step Json) (request : Json) : Prop :=
  let ⟨action, thorough, milliseconds⟩ := step
  request
    = Json.mkObj [(
      "perform",
      Json.mkObj [
        ("action", action),
        ("thorough", toJson thorough), ("within", toJson milliseconds)
      ]
    )]

/--
Before calling the system under test, decode all actions and their inputs. If any member is malformed, run no actions. Otherwise, launch the actions together. After all actions finish, collect one set of sightings. Return the actual responses in request order, regardless of completion order.
-/
@[rule "For a group of two or more actions, the runner must send together with one shared budget."]
def together (step : Step (List Json)) (request : Json) : Prop :=
  let ⟨actions, thorough, milliseconds⟩ := step
  actions.length ≥ 2
    ∧ request
      = Json.mkObj [(
        "together",
        Json.mkObj [
          ("actions", toJson actions),
          ("thorough", toJson thorough), ("within", toJson milliseconds)
        ]
      )]

/--
Example: {"performed":{"returned":"ok","announced":[],"sightings":[{"observer":"balance","view":100}]}}. For together, use performedTogether with an array of actual responses. Only if the announcements are unknown, omit announced or send null. An empty array means there were no announcements. The optional reached field contains an array of probe names for exploration. The runner must distinguish an unreadable reply from a readable disagreement. For example, an actual response can differ from the expected response in a readable reply.
-/
@[rule "Even if the runner requests no observers, the driver must supply returned and sightings."]
def readable (expected : Expected) (reply : Json) : Prop :=
  let body :=
    reply.getObjValD (if expected.actionCount > 1 then "performedTogether" else "performed")
  let notices := body.getObjValD "announced"
  let views := (body.getObjValAs? (List Json) "sightings").toOption
  (body.getObjVal? "returned").isOk
    ∧ (expected.actionCount > 1
      → (body.getObjValD "returned").getArr?.toOption.map (·.size) = some expected.actionCount)
    ∧ (notices.isNull ∨ notices.getArr?.isOk) ∧ views.isSome
    ∧ ((views.getD []).map (fun v => (v.getObjValAs? String "observer").toOption)).Perm
      (expected.observers.map some)
    ∧ ∀ v ∈ views.getD [], (v.getObjVal? "view").isOk

instance (expected : Expected) (reply : Json) : Decidable (readable expected reply) := by
  unfold readable; infer_instance

/--
A driver can serve several scripts. After a timeout or unexpected end of input, discard that process. A replacement must greet before taking another script.
-/
@[rule "On normal shutdown, the runner must send the JSON string \"stop\". The driver must exit without a reply."]
def stop (request : Json) (reply : Option Json) : Prop := request = .str "stop" ∧ reply = none

/--
In run, laws and reach with a driver, allow 1500 milliseconds from sending stop.
Keep supervising the driver while sending the request and waiting for exit.
Terminate a driver that exceeds this allowance. Bound cleanup after termination as well.
Report a failed send, an overdue exit or a nonzero exit as a driver error.
Return 2 unless the run already established a failure.
Let all workers finish before returning. Release a failed driver on exceptional exits.
-/
@[rule "Shutdown must finish within the allowance. The runner must report an unsuccessful shutdown."]
def shutdown (sent : Bool × Option (Nat × Nat)) (success : Bool) : Prop :=
  success = (sent.1 && sent.2.any fun (elapsed, code) => elapsed ≤ 1500 && code == 0)

#guard (rules_for% [shutdown]).permits (true, some (1500, 0)) true
#guard (rules_for% [shutdown]).permits (true, some (1501, 0)) false
#guard (rules_for% [shutdown]).permits (true, some (1, 3)) false
#guard (rules_for% [shutdown]).permits (true, none) false

inductive SessionState where
  | idle
  | running
  | ended
deriving DecidableEq

inductive Command where
  | hello
  | start
  | perform
  | together
  | stop
  | endOfInput

structure Dispatch where
  before : SessionState
  command : Command
  concurrent : Bool

inductive HostEffect where
  | identify
  | replace
  | execute
  | finish
  | reject
deriving DecidableEq

/--
The runner's sending rules and the driver's receiving rules differ. Accept exactly one command per
request. A request is the string stop or an object with one key and an object value. The key is hello,
start, perform or together. Even if only one key is a command, reject extra outer keys. Ignore unknown
fields inside a valid body. Before dispatch, reject an unknown command or malformed request. Explain the
error on standard error. Send no reply for that request. Keep earlier replies. Exit with status 1. On
stop or end of input, close the session. Exit with status 0 without a reply.

Answer every hello object with protocol 2 and the driver's own fingerprint. This includes empty objects
and objects with a different version or fingerprint. The runner decides compatibility. The host accepts
start without a prior hello. Require text values for scenario and run. Before calling the factory again,
release the previous session, even for the same run. On every exit, close the last session. The runner
times start. The factory receives no budget. The host ignores start.within.

For perform and together, require a Boolean thorough. The runner supplies within. If the sender omits
within, the host applies no limit. If present, within must contain a nonnegative signed 64-bit integer
in milliseconds. Zero means the budget has expired. Even at zero, make the call. A completed step can
still produce a reply. The runner enforces the outer timeout. If a callback fails, the host issues a
diagnostic. It ends the conversation with status 1 without a partial reply.

In C#, for a positive limit up to 4294967294 milliseconds, schedule cancellation. For a larger limit,
provide a cancellable token without a local timer. If a cancellation exception escapes after the token
expires, report that the driver gave up. In Rust, pass the entire duration to limit. The driver must
arrange timeouts for blocking calls.
-/
@[rule "A greeting identifies the driver. It must not start or reset a session. Only start creates a session."]
def dispatch (request : Dispatch) (effect : HostEffect) : Prop :=
  effect
    = match request.before, request.command with
      | .ended, _ => .finish
      | _, .hello => .identify
      | _, .start => .replace
      | _, .stop
      | _, .endOfInput =>
        .finish
      | .running, .perform => .execute
      | .running, .together => if request.concurrent then .execute else .reject
      | _, _ => .reject

structure ViewSchedule where
  thorough : Bool
  observers : List (String × Bool)

/--
These rules apply to generated hosts. The runner accepts the required sightings in any order. Invoke
fixtures through the same dispatch as actions. Even for silence, write announced as an array. Before
observation, collect notices once per step. Write one sightings array with shownAs names. A group has
one shared session and one final report. The author cannot group fixtures. The C# host dispatches by
action name without rechecking that restriction.

C# 15: compile the vocabulary as a .rulebook.json AdditionalFiles item. Use the driver generator as the
analyzer. Use Reglur.Driver as the runtime. Return Driver.Serve from Main. Its factory receives a Run
(Id and Scenario) and returns a fresh Driver. When an IDisposable session ends, dispose of it. During
each step, expose the protected Cancellation token. The group and observers share this token. After the
step, reset it. With no limit, use CancellationToken.None. At zero, cancel immediately. Pass the token
into blocking calls. Start group members together. Wait for all members to finish. Report the first
failure in request order.

Rust: use reglur_driver::rulebook!("../../vending.rulebook.json"); at the library root. The vocabulary
path is relative to the crate manifest. Import the generated items in the binary. Return serve's
ExitCode. Its factory borrows a Run with id() and scenario() and returns a fresh Driver implementation.
Before replacement, drop the old implementation. The optional trait method fn limit(&mut self, limit:
Option<std::time::Duration>) runs before each action, including fixtures. None means no limit. The
default implementation does nothing. Reject together instead of executing a sequence.

The vending machine has both drivers. Compare `examples/vending/csharp/Vending.Driver` with
`examples/vending/rust/driver`. Both use `vending.rulebook.json`.
-/
@[rule "After draining notices, the driver must call regular observers first. On thorough steps, it must then call slow observers. Each group must follow vocabulary order."]
def observationOrder (step : ViewSchedule) (names : List String) : Prop :=
  names
    = ((step.observers.filter (fun o => !o.2))
      ++ (step.observers.filter (fun o => step.thorough && o.2))).map Prod.fst

structure SessionAction where
  limitMillis : Option Nat
  validAction : Bool

inductive SessionCall where
  | limit (millis : Option Nat)
  | dispatch
deriving DecidableEq

/--
After the transport reads the envelope, Session::perform takes the action value directly. Pass the supplied limit, including zero or no limit. For a malformed payload or unknown action, the adapter returns Err. It skips the driver action, notice collection and observer calls. For a valid action, it follows the usual observation order.
-/
@[rule "Before decoding, the Rust session adapter must pass the limit to the driver. It must dispatch only valid actions."]
def sessionCalls (step : SessionAction) (calls : List SessionCall) : Prop :=
  calls = [.limit step.limitMillis] ++ if step.validAction then [.dispatch] else []

inductive StreamInput where
  | blank
  | stop
  | eof
  | readFailure
  | rejected
  | reply
  | writeFailure
  | flushFailure

inductive StreamResult where
  | next
  | done
  | readError
  | requestError
  | answerError
deriving DecidableEq

structure StreamEffect where
  write : Bool
  flush : Bool
  result : StreamResult
deriving DecidableEq

/--
The public runtime function has this signature: reglur_driver::converse<S: Session>(fingerprint: &str,
start: impl FnMut(&Run) -> S, requests: impl std::io::BufRead, answers: impl std::io::Write) ->
Result<(), String>. Supply a generated session or implement Session directly. The runtime validates the
envelope. It passes the action JSON unchanged to the session. The session interprets the action. Use the
same dispatch and session lifetime as on standard streams.

Read UTF-8 lines as with BufRead::lines, including a final line without LF. Before parsing, trim each
line with str::trim. Invalid UTF-8 is a read error. A blank line requires no request or reply. Write one
JSON value followed by LF. The flags indicate attempts. Finish writing before flushing. If output fails,
earlier bytes can remain, including part of the current reply. Do not retry the request. On stop or EOF,
the runtime returns Ok(()). Leave any lines after stop unread in the supplied reader.
-/
@[rule "On a stream, the Rust runtime must skip blank lines. Before reading again, it must flush each reply. At the first failure, it must stop."]
def streamEffect (input : StreamInput) (effect : StreamEffect) : Prop :=
  effect
    = match input with
      | .blank => ⟨false, false, .next⟩
      | .stop | .eof => ⟨false, false, .done⟩
      | .readFailure => ⟨false, false, .readError⟩
      | .rejected => ⟨false, false, .requestError⟩
      | .reply => ⟨true, true, .next⟩
      | .writeFailure => ⟨true, false, .answerError⟩
      | .flushFailure => ⟨true, true, .answerError⟩

inductive DriverFailure where
  | read (reason : String)
  | reject (request reason : String)
  | panic (request : String) (message : Option String)
  | answer (request reason : String)

/--
Return Err with the failure stage and cause. For handling and output errors, include the trimmed request. Preserve the callback error or I/O message. Catch unwinding panics from the start factory and Session::perform. For a string slice or owned String, preserve the panic message. For other payloads, report a missing message. Normal Rust panic hooks still run. The runtime cannot catch aborts. It need not catch panics in transport code or destructors. The runtime function serve(fingerprint, start) uses standard streams. On failure, it prints the error to standard error. It returns ExitCode::FAILURE for an error or SUCCESS for Ok.
-/
@[rule "If the failed request is available, the Rust runtime must identify it. It must distinguish a driver panic from a returned error."]
def streamFailure
    (failure : DriverFailure) (report : StreamResult × Option String × Bool × Option String)
    : Prop :=
  report
    = match failure with
      | .read reason => (.readError, none, false, some reason)
      | .reject request reason => (.requestError, some request, false, some reason)
      | .panic request message => (.requestError, some request, true, message)
      | .answer request reason => (.answerError, some request, false, some reason)

-- Check the production request encoders against the declarations above.
-- Leave actions opaque: the envelope must preserve any rulebook's payload.
open Reglur

@[evidence "Every start request carries the scenario, run identifier and budget."]
theorem startRequest (scenario run : String) (ms : Nat)
    : start ⟨scenario, run, ms⟩
      (withBudget (toJson (Request.start scenario run : Request Json)) ms, .str "started") := by
  constructor <;> rfl

@[evidence "The perform request preserves the action, observation mode and budget."]
theorem singleRequest (action : Json) (thorough : Bool) (ms : Nat)
    : perform ⟨action, thorough, ms⟩
      (withBudget (toJson (Request.perform action thorough)) ms) := by
  rfl

@[evidence "The together request preserves the entire list in request order."]
theorem groupRequest (actions : List Json) (thorough : Bool) (ms : Nat) (group : actions.length ≥ 2)
    : together ⟨actions, thorough, ms⟩
      (withBudget (toJson (Request.together actions thorough)) ms) :=
  ⟨group, rfl⟩

#guard ([none, some "book"] : List (Option String)).all fun ours =>
  [1, 2, 3].all fun version =>
    [none, some "book", some "other"].all fun theirs =>
      let reply :=
        Json.mkObj
          [("hello", Json.mkObj [("protocol", toJson version), ("fingerprint", toJson theirs)])]
      (checkGreeting ours reply).isOk == decide (compatible ours ⟨version, theirs⟩)

example : stop (toJson (Request.stop : Request Json)) none := ⟨rfl, rfl⟩

open Execution.Observations

private def agrees (group : Bool) (outcome : ExpectedOutcome) (report : Report) : Bool :=
  let key := if group then "performedTogether" else "performed"
  let values := fun xs : List String => if group then toJson xs else toJson xs.head?
  let views :=
    report.observations.map fun v => Json.mkObj [("observer", v.observer), ("view", v.value)]
  let body :=
    Json.mkObj [
      ("returned", values report.responses),
      ("announced", toJson report.announcements), ("sightings", toJson views)
    ]
  let expected := outcome.observations.map fun v => (v.observer, Json.str v.value)
  let answer := Json.mkObj [(key, body)]
  let accepted :=
    match checkAnswer [] (values outcome.responses) (toJson outcome.announcements) expected answer
      key with
    | .ok (_, none) => true
    | _ => false
  accepted == agreement.permits outcome report
    && (readReport (expected.map Prod.fst) answer key (if group then some 2 else none)).isOk
      == decide (readable ⟨outcome.responses.length, expected.map Prod.fst⟩ answer)

#guard [true, false].all fun group =>
  let a : Observation := ⟨"balance", "100"⟩
  let b : Observation := ⟨"owner", "Jane"⟩
  let responses := if group then ["ok", "refused"] else ["ok"]
  let outcome : ExpectedOutcome := ⟨responses, ["first", "second"], [a, b]⟩
  [responses, ["refused"]].all fun returned =>
    [none, some [], some ["first", "second"], some ["second", "first"]].all fun notices =>
      [[a, b], [b, a], [a], [a, a, b], [a, b, ⟨"extra", "x"⟩], [a, ⟨"owner", "Joe"⟩]].all
        fun views => agrees group outcome ⟨returned, notices, views⟩

structure ProbeProject where
  enabled : Bool
  direct : Bool
  marked : Bool
  csharp : Bool

/--
After the driver's project references, import Reglur.Probes.targets. Set ReglurSut="true" on each direct
ProjectReference to instrument. Build the driver with dotnet build -p:ReglurProbes=true. A reference
from a marked project does not transfer the mark. The marked project must leave
CustomBeforeMicrosoftCommonTargets available. Do not edit the system under test. Do not add a runtime
dependency to it. Build with the C# compiler's Instrument=TestCoverage and its payload helper. Use
separate intermediate and output directories. Run the driver from its normal location. Building again
without probes restores plain assemblies there.

See `examples/vending/csharp/Vending.Driver/Vending.Driver.csproj`. Only the reference to the vending
machine has the `ReglurSut` attribute.
-/
@[rule "Only probe builds may instrument C# projects. The driver must directly reference each such project as a system under test."]
def instrumented (project : ProbeProject) (enabled : Bool) : Prop :=
  enabled = (project.enabled && project.direct && project.marked && project.csharp)

structure ProbeSpan where
  project : String
  file : String
  line : Nat
  column : Nat

def placeName (span : ProbeSpan) : Option String := do
  let path := span.file.replace "\\" "/"
  guard (! path.toLower.endsWith ".g.cs")
  let name :=
    if span.project.isEmpty then
      (path.splitOn "/").getLast?.getD ""
    else
      s!"{span.project}:{path}"
  return s!"{name}:{span.line + 1}:{span.column + 1}"

/--
Give each marked project a distinct ReglurProjectId. By default, use its project
name. Make paths relative to ReglurRepositoryRoot, using forward slashes.
By default, find the enclosing repository or use the project directory.
Keep the spelling of the path. For an unmapped file, including those from
older assemblies, keep the file name alone. Ignore generated files ending
in .g.cs in any letter case. Use one-based line numbers and UTF-16 columns.
End positions, method numbers and assembly names do not distinguish places.
-/
@[rule "A mapped source location must identify its project, path and starting position."]
def probeName (span : ProbeSpan) (name : Option String) : Prop := name = placeName span

private def sampleSpan : ProbeSpan := ⟨"App", "src\\View.cs", 0, 3⟩

#guard placeName sampleSpan == some "App:src/View.cs:1:4"
#guard placeName { sampleSpan with project := "" } == some "View.cs:1:4"
#guard placeName { sampleSpan with file := "src/View.G.CS" } == none

/--
Set REGLUR_PROBE_INVENTORY to a file path for one driver conversation.
List the distinct locations in the compiler maps of loaded instrumented
assemblies. Include locations with no hits. Keep this inventory separate
from the list of locations reached. Neither list measures the strength of
an assertion. An assembly that never loaded contributes no locations.
-/
@[rule "The inventory must include each eligible location once, whether it ran or not."]
def probeInventory (spans : List ProbeSpan) (places : List String) : Prop :=
  places.mergeSort = (spans.filterMap placeName).eraseDups.mergeSort

#guard (rules_for% [probeInventory]).permits
  [
    sampleSpan, sampleSpan, { sampleSpan with project := "Lib" },
    { sampleSpan with file := "test/View.cs" }
  ]
  ["App:src/View.cs:1:4", "Lib:src/View.cs:1:4", "App:test/View.cs:1:4"]

structure ProbeBatch where
  parent : List String
  children : List (List String)
  reported : List String

/--
In a child host, wrap the work in DriverHost.CaptureChildProbes(). With
inventory enabled, dispose that scope before exit. Wait for the process
to finish within the step. Merge its completed report at the next
collection in this conversation. Discard partial files. A process killed
before writing its report supplies no hits. Include the child's inventory
even for code that ran only in the child.
-/
@[rule "A completed child report must contribute new places on the same terms as the driver's own hits."]
def childHits (batch : ProbeBatch) (places : List String) : Prop :=
  places.mergeSort
    = ((batch.parent ++ batch.children.flatten).eraseDups.filter
      (! batch.reported.contains ·)).mergeSort

#guard (rules_for% [childHits]).permits ⟨["a"], [["a", "b"], ["b", "c"]], ["c"]⟩ ["a", "b"]
#guard ! (rules_for% [childHits]).permits ⟨[], [["b"]], []⟩ []

structure ProbeWindow where
  reported : List String
  hits : List ProbeSpan

def discoveries (window : ProbeWindow) : List String :=
  (window.hits.filterMap placeName).eraseDups.filter (! window.reported.contains ·)

def reachedField (window : ProbeWindow) : Option (List String) :=
  let fresh := discoveries window
  if fresh.isEmpty then none else some fresh.mergeSort

/--
A driver conversation starts with an empty set of reported names. After a successful perform or together, wait for notices and all requested observations. Then collect all set flags from previously loaded and newly loaded assemblies. Include startup, setup and any other hits since the previous collection. On hello, start, stop or failure, do not collect hits. A group has one collection. A later start replaces the session but keeps the set. A fresh driver process starts over.

Even for a fixture, add the new names to the set. The runner ignores fixture reports. If the driver first reports a place during setup, later hits cannot rediscover it in that conversation. The runner separately combines business hits across restarts. Order within reached does not matter.
-/
@[rule "The C# driver must report each new place once per conversation, including setup. If no places are new, it must omit reached."]
def probeReport (window : ProbeWindow) (reached : Option (List String)) : Prop :=
  reached.map (fun xs => xs.mergeSort) = reachedField window

inductive ProbeEvent where
  | hello
  | start
  | fixture
  | action
  | group
  | stop
  | failure

structure ProbeInterval where
  event : ProbeEvent
  hits : List ProbeSpan

def probeWindows (history : List ProbeInterval) : List ProbeWindow := Id.run do
  let mut windows := []
  let mut seen := []
  let mut pending := []
  for interval in history do
    pending := pending ++ interval.hits
    match interval.event with
    | .hello | .start => continue
    | .stop | .failure => break
    | .fixture | .action | .group =>
      let window := ProbeWindow.mk seen pending
      windows := window :: windows
      seen := discoveries window ++ seen
      pending := []
  return windows.reverse

/--
Supply the hits up to and including each event in one conversation. For a completed step include all its requested observations. Give the resulting windows to probeReport in order. A new process starts with an empty history.
-/
@[rule "After each completed fixture, action or group, the driver must collect hits once. It must retain startup hits until collection. It must remember reported places across starts."]
def probeHistory (history : List ProbeInterval) (reports : List (Option (List String))) : Prop :=
  reports.map (fun names => names.map (fun xs => xs.mergeSort))
    = (probeWindows history).map reachedField

structure ProbeFlag where
  method : Nat
  flag : Nat
  set : Bool
  spans : List ProbeSpan

@[rule "A set compiler flag denotes the span at the same position in its method. The driver must ignore flags without a span."]
def probeHit (input : ProbeFlag) (place : Option String) : Prop :=
  place = if input.set && input.method != 0 then input.spans[input.flag]?.bind placeName else none

run_meta do
  addDocStringCore ``probeHit
    ("For binary interoperability, compile an internal static \
        Microsoft.CodeAnalysis.Runtime.Instrumentation class into each marked assembly. Exclude \
        this class from code coverage. Provide public static bool[] CreatePayload(System.Guid \
        mvid, int methodToken, int fileIndex, ref bool[] payload, int payloadLength). Also provide \
        the overload with int[] fileIndices instead of int fileIndex. Concurrent first calls must \
        install a single flag array. Each call must return that same array. Publish it in static \
        bool[][][] Payloads[methodToken >> 12][methodToken & 4095] with 4096 slots per level. \
        After publication, increment static int[] Changes at index 0. Method numbers are one-based \
        MethodDef rows. Ignore dynamic, uninstrumented or unreadable assemblies and unresolvable \
        spans. A set flag remains set. Background changes that collection misses can appear later.\
        \n\n"
      ++ "Read Roslyn's <DynamicAnalysisData> resource. It starts with ASCII DAMD, then bytes 0 \
        and 2. Four little-endian Int32 values follow: document count, method count, GUID heap \
        bytes and blob heap bytes. Document rows contain a name blob offset, GUID index and hash \
        blob offset. Method rows contain a span blob offset, zero for none. The GUID and blob \
        heaps follow. Heaps of up to 65535 bytes use two-byte references. Larger heaps use \
        four-byte references. Blob lengths and numbers use ECMA-335 compressed integers. A name \
        blob starts with a separator byte followed by offsets of UTF-8 path component blobs.\n\n"
      ++ "Start a span blob with a one-based document number. Read the line extent and column \
        extent. For a multiline span, the column extent is signed. Two zero extents switch to the \
        next document number without consuming a flag. The first actual span starts at the next \
        unsigned line and column. Later starts add signed line and column deltas to the previous \
        start, even across a document switch.")

end ReglurSpec.Protocol
