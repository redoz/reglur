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
@[rule "Greet once before starting any scenario. Require protocol 2 and reject unequal known fingerprints."]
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

/-- For example, {"start":{"scenario":"Refund","run":"r1","within":5000}}. Discard all previous scenario state, including handle bindings. Use the run identifier to distinguish names and logs. -/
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

/-- Launch the actions together. Collect one set of sightings after all actions finish. The order of returned values follows the request, not completion order. -/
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
