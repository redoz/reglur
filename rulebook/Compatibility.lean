import ReglurSpec

/-!
Run this chapter's checks against a separately built rulebook executable.
The executable may be produced by another implementation of Reglur.
-/

open Lean ReglurSpec ReglurSpec.Commands

local instance (name line : String) : Decidable (chapterLine name line) := by
  unfold chapterLine; infer_instance
local instance (counts : Nat × Nat) (text : String) : Decidable (runSummary counts text) := by
  unfold runSummary; infer_instance
local instance (kept : Nat) (text : String) : Decidable (lawSummary kept text) := by
  unfold lawSummary; infer_instance
local instance (counts : Nat × Nat) (text : String) : Decidable (modelSummary counts text) := by
  unfold modelSummary; infer_instance

private def invoke (program : String) (args : Array String) (expected : Nat) : IO String := do
  let result ← IO.Process.output { cmd := ← Reglur.driverCommand program, args }
  unless result.exitCode.toNat == expected do
    throw (IO.userError s!"{args}: expected exit {expected}, got {result.exitCode}\
      \n{result.stderr}\
      \n{result.stdout}")
  return result.stdout.replace "\r\n" "\n"

private def verifyFile (path : String) : IO Unit := do
  let file ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  if let .error why := Protocol.Vocabulary.validate file then
    throw (IO.userError s!"{path}: {why}")
  IO.println s!"Vocabulary accepted: {path}"

private def commands (program driver : String) : IO Unit := do
  let listed ← invoke program #["list"] 0
  let expected := rulebook.scripts.map fun s => Script.mk s.name s.steps.length
  let lines := (listed.trimAsciiEnd.toString.splitOn "\n")
  letI : Decidable (listing expected lines) := by unfold listing; infer_instance
  unless decide (listing expected lines) do
    throw (IO.userError "list disagrees with the recorded scripts")
  let chapters ← invoke program #["chapters"] 0
  let names := rulebook.chapters.map (·.name.toString)
  let shown :=
    (chapters.splitOn "\n").filterMap fun line =>
      names.find? fun name => decide (chapterLine name line)
  letI : Decidable (Commands.contents names shown) := by unfold Commands.contents; infer_instance
  unless decide (Commands.contents names shown) do
    throw (IO.userError "chapters omitted or duplicated a declaration")
  IO.FS.withTempDir fun dir => do
    let html := dir / "book.html"
    let typst := dir / "book.typ"
    discard <| invoke program #["report", html.toString] 0
    discard <| invoke program #["report", "--typst", typst.toString] 0
    let edition ← IO.FS.readFile html
    let source ← IO.FS.readFile typst
    unless edition.startsWith "<!doctype html>" && source.startsWith "#let book = json(bytes(" do
      throw (IO.userError "report format disagrees with the requested edition")
    let firstTitle := fun (marker : String) (endTag : String) =>
      (((edition.splitOn marker)[1]?.getD "").splitOn endTag).headD ""
    let first := (firstTitle "<span class=\"title\">" "</span>", firstTitle "<h2>" "</h2>")
    unless (rules_for% [Publication.domainFirst]).permits true first do
      throw (IO.userError "the domain model must come first in the contents and the book")
  let vocabulary ← IO.ofExcept (Json.parse (← invoke program #["vocabulary"] 0))
  IO.ofExcept (Protocol.Vocabulary.validate vocabulary)
  let some reference := rulebook.vocabulary
    | throw (IO.userError "missing reference vocabulary")
  unless Reglur.sameJson vocabulary (← IO.ofExcept (Json.parse reference)) do
    throw (IO.userError "the generated driver contract differs")
  IO.FS.withTempFile fun handle path => do
    handle.putStrLn vocabulary.compress
    handle.flush
    discard <| invoke program #["vocabulary", "--check", path.toString] 0
    handle.putStrLn "not JSON"
    handle.flush
    discard <| invoke program #["vocabulary", "--check", path.toString] 1
  discard <| invoke program #["run", "--only", "no such scenario", driver] 2
  discard <| invoke program #["run", "--jobs", "-1", "--jobs", "2", driver] 2
  discard <| invoke program #["laws", "--jobs", "1", driver] 2
  discard <| invoke program #["laws", "--only"] 2
  discard <| invoke program #["laws", "--only", "no such law", driver] 2
  discard <| invoke program #["reach"] 2
  let prediction ← invoke program #["laws"] 0
  unless decide (modelSummary (expected.length, 0) prediction) do
    throw (IO.userError s!"incorrect model law counts: {prediction}")
  let observed ← invoke program #["laws", driver] 0
  unless decide (lawSummary expected.length observed) do
    throw (IO.userError s!"incorrect driver law counts: {observed}")
  let fault ← invoke program #["laws", "--only", "report a conflict", driver, "--first-only"] 1
  let conflicts :=
    rulebook.scripts.countP fun script =>
      script.steps.any fun step =>
        step.actions.any fun
          | .resolve requests => requests.contains .includeChapter && requests.contains .omitChapter
          | _ => false
  unless decide (lawSummary (conflicts - 1) fault)
      && fault.contains s!"{expected.length - conflicts} with no applicable law" do
    throw (IO.userError s!"incorrect conflict count: {fault}")
  let filter : Selection := ⟨expected.map (·.name), some "Reversing"⟩
  let chosen := [
    "Reversing the requirements does not resolve a conflict.",
    "Reversing the declaration order leaves the domain valid."
  ]
  letI : Decidable (selected filter chosen) := by unfold selected; infer_instance
  unless decide (selected filter chosen) do
    throw (IO.userError "unexpected reference selection")
  let summary ←
    invoke program #["run", "--only", "--jobs", "--only", "Reversing", "--jobs", "02", driver] 0
  let counts := (chosen.length, chosen.length)
  unless decide (runSummary counts summary) do
    throw (IO.userError s!"incorrect selection: {summary}")
  discard <|
    invoke program #["run", "--only", "Reversing the requirements", driver, "--first-only"] 1
  for workers in [1, 2] do
    let pending := expected.length - 2 * workers
    let outcome := Results.mk workers workers pending
    let code := (1 : Nat)
    unless (rules_for% [exitStatus]).permits outcome code do
      throw (IO.userError "unexpected status")
    let mixed ←
      invoke program #["run", "--jobs", toString workers, (← IO.appPath).toString, "--mixed"] code
    unless mixed.contains "FAIL  " && mixed.contains "CUT SHORT  "
        && mixed.contains s!"{workers} failed, {workers} cut short, {pending} not run" do
      throw (IO.userError s!"a malformed reply lost an earlier result: {mixed}")
  for command in ["run", "laws"] do
    discard <| invoke program #[command, driver, "--first-only", "--fail-on-stop"] 1
  IO.println s!"Command checks passed: {expected.length} scripts, {names.length} chapters, \
    vocabulary, model and driver laws, selection, parallel replay and exit codes 0/1/2"

-- Play the other end of the published exchange. Do not call Courses.perform:
-- the driver controls the last response independently of the model.
private def serveOrder (mode : String) : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  let read := do IO.ofExcept (Json.parse (← input.getLine))
  let send (j : Json) := do
    output.putStrLn j.compress
    output.flush
  let hello ← read
  let greeting ← IO.ofExcept (hello.getObjVal? "hello")
  unless greeting.getObjValD "protocol" == toJson (2 : Nat)
      && greeting.getObjValD "fingerprint" == toJson Exchange.exampleBook.fingerprint do
    throw (IO.userError "unexpected course greeting")
  send (Json.mkObj [("hello", Json.mkObj [("protocol", toJson (2 : Nat)), ("fingerprint", .null)])])
  let start := (← read).getObjValD "start"
  unless start.getObjValD "scenario" == .str "Add twice" && (start.getObjValAs? String "run").isOk
      && (start.getObjValAs? Nat "within").isOk do
    throw (IO.userError "expected start")
  send (.str (if mode == "bad-start" then "ready" else "started"))
  for amount in [2, 3] do
    let request := (← read).getObjValD "perform"
    let add := (request.getObjValD "action").getObjValD "add"
    unless add.getObjValD "amount" == toJson amount && request.getObjValD "thorough" == .bool true
        && (request.getObjValAs? Nat "within").isOk do
      throw (IO.userError "expected thorough addition")
    let total :=
      if mode == "wrong-unknown" then
        9
      else if amount == 2 then
        2
      else
        mode.toNat?.getD 5
    let reply := (Exchange.reply (amount == 2) total).getObjValD "performed"
    let views ← IO.ofExcept (reply.getObjValAs? (List Json) "sightings")
    let sightings := if mode == "duplicate" then views ++ views.take 1 else views
    let notices :=
      match mode with
      | "bad-notices" => Json.str "added"
      | "null-notices" | "wrong-unknown" => Json.null
      | "silent" => Json.arr #[]
      | _ => reply.getObjValD "announced"
    let body :=
      Json.mkObj [("returned", reply.getObjValD "returned"), ("sightings", toJson sightings)]
    let reported := if mode == "no-notices" then body else body.setObjVal! "announced" notices
    send (Json.mkObj [("performed", reported)])
    if ["no-notices", "null-notices", "bad-notices", "duplicate"].contains mode then return
    if mode == "silent" || mode == "wrong-unknown" then break
  unless (← read) == .str "stop" do
    throw (IO.userError "expected stop")

private def checkExchange (program : String) : IO Unit := do
  let driver := (← IO.appPath).toString
  let actual ← IO.ofExcept (Json.parse (← invoke program #["vocabulary"] 0))
  let some reference := Exchange.exampleBook.vocabulary
    | throw (IO.userError "no course vocabulary")
  unless Reglur.sameJson actual (← IO.ofExcept (Json.parse reference)) do
    throw (IO.userError "course vocabulary differs")
  for total in [5, 4, 1] do
    let run ←
      invoke program #["run", driver, "--reply", toString total] (if total == 5 then 0 else 1)
    let laws ←
      invoke program #["laws", driver, "--reply", toString total] (if total < 2 then 1 else 0)
    let passes := (decide (runSummary (1, 1) run), decide (lawSummary 1 laws))
    letI : Decidable (Authoring.Worked.verdicts total passes) := by
      unfold Authoring.Worked.verdicts; infer_instance
    unless decide (Authoring.Worked.verdicts total passes) do
      throw (IO.userError s!"{run}\
        \n{laws}")
    IO.println s!"Final seat count {total}: model agrees = {passes.1}, law holds = {passes.2}"
  discard <| invoke program #["run", driver, "--reply", "silent"] 1
  discard <| invoke program #["run", driver, "--reply", "wrong-unknown"] 1
  for mode in ["duplicate", "bad-start", "bad-notices", "no-notices", "null-notices"] do
    for command in ["run", "laws"] do
      let output ← invoke program #[command, driver, "--reply", mode] 2
      if ["no-notices", "null-notices"].contains mode
          && ! output.contains "announcements unknown" then
        throw (IO.userError s!"missing announcement diagnostic: {output}")
  IO.println "Both commands distinguished incomplete reports from disagreements."
  let [law] := Exchange.exampleBook.laws
    | throw (IO.userError "expected one order total law")
  let unused := { law with check := fun _ => .ok none }
  let incomplete := { Exchange.exampleBook with laws := [law, unused] }
  let model ← incomplete.holdRulesToLaws
  unless model == 2 do
    throw (IO.userError "a duplicate title hid an unused model check")
  let checkResults :=
    fun (laws : List Reglur.Law) (reply : String) (status : UInt32)
        (expected : List (Nat × Nat × Reglur.CheckResult)) => do
      let events ← IO.mkRef #[]
      let book := { Exchange.exampleBook with laws }
      let code ←
        book.holdToLaws driver #["--reply", reply] "audit"
          (onEvaluation := some fun event => events.modify (·.push event))
      let results ← events.get
      unless code == status && results.all (fun e => e.scenario == 1 && e.run == "audit-L1")
          && results.toList.map (fun e => (e.step, e.selection, e.result)) == expected do
        throw (IO.userError
          s!"incorrect driver evidence for {reply}: status {code}, {toJson results}")
  checkResults [law, unused] "5" 2 [(1, 1, .kept), (2, 1, .kept)]
  checkResults [unused, law] "1" 1 [(1, 2, .kept), (2, 2, .broken)]
  checkResults [law] "null-notices" 2 [(1, 1, .incomplete)]
  let unreadable := { law with check := fun _ => .error "unreadable observation" }
  checkResults [law, unreadable] "5" 2 [(1, 1, .kept), (1, 2, .unreadable)]
  IO.println
    "Driver evidence distinguished skipped, kept, broken, incomplete and unreadable checks."

private def mixedReplies : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  let respond := fun reply => do
    discard input.getLine
    output.putStrLn reply
    output.flush
  respond "{\"hello\":{\"protocol\":2,\"fingerprint\":null}}"
  respond "\"started\""
  respond "{\"performed\":{\"returned\":\"wrong\",\"announced\":[],\"sightings\":[]}}"
  respond "\"started\""
  respond "malformed"

private def controlDriver (mode : String) : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  let send (message : Json) := do
    output.putStrLn message.compress
    output.flush
  let mut run := ""
  let mut held := false
  let mut stack : List Nat := []
  let mut callbacks : List Nat := []
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let message ← IO.ofExcept (Json.parse line)
    if message == .str "stop" then break
    if let .ok hello := message.getObjVal? "hello" then
      send
        (if mode == "stale" then
           message.setObjVal! "hello" (hello.setObjVal! "fingerprint" "old")
         else
           message)
      continue
    if let .ok start := message.getObjVal? "start" then
      if mode == "series" && !run.isEmpty then
        let word := (run.splitOn "-").headD ""
        let path : System.FilePath := ".reglur" / "runs" / word / (run ++ ".json")
        unless ← path.pathExists do
          throw (IO.userError s!"the preceding attempt was not saved: {run}")
      run ← IO.ofExcept (start.getObjValAs? String "run")
      held := false
      stack := []
      callbacks := []
      send (.str "started")
      continue
    if mode == "mixed" && run.endsWith "5" then
      send .null
      return
    let checkName := fun (request : Json) => do
      let who ← IO.ofExcept ((request.getObjValD "acquire").getObjValAs? String "who")
      unless who.endsWith ("-" ++ run) do
        throw (IO.userError "stale participant")
    let group := message.getObjValD "together"
    let mut response := Json.bool true
    if !group.isNull then
      let requests ← IO.ofExcept (group.getObjValAs? (List Json) "actions")
      unless requests.length == 2 && group.getObjValD "thorough" == .bool false do
        throw (IO.userError "expected two simultaneous, quick requests")
      requests.forM checkName
      held := true
      response := toJson [mode != "second", mode == "second" || mode == "double"]
    else
      let request := (message.getObjValD "perform").getObjValD "action"
      if let .ok add := request.getObjVal? "register" then
        stack := (← IO.ofExcept (add.getObjValAs? Nat "number")) :: stack
      else if request == .str "schedule" then
        let wrong :=
          ["wrong", "mixed", "series"].contains mode || (mode == "flaky" && run.endsWith "-0-L4")
        callbacks := if wrong then [2, 3, 1] else stack
      else if let .ok showTicket := request.getObjVal? "present" then
        response := .bool (showTicket.getObjValD "ticket" == .str ("ticket-" ++ run))
      else
        checkName request
        response := .bool (!held || mode == "late")
        held := true
    let view :=
      Json.mkObj [
        ("callbacks", toJson callbacks),
        ("ticket", if held then .str ("ticket-" ++ run) else .null)
      ]
    let sighting := Json.mkObj [("observer", "execution"), ("view", view)]
    let sightings :=
      match mode with
      | "missing" => #[]
      | "duplicate" => #[sighting, sighting]
      | _ => #[sighting]
    let key := if group.isNull then "performed" else "performedTogether"
    let report :=
      Json.mkObj [("returned", response), ("announced", .arr #[]), ("sightings", .arr sightings)]
    let report :=
      if mode == "probes" then
        report.setObjVal! "reached" (toJson [if group.isNull then "single" else "group"])
      else
        report
    send (Json.mkObj [(key, report)])

def main (args : List String) : IO Unit := do
  if let ["--control", mode] := args then return ← controlDriver mode
  if args == ["--mixed"] then return ← mixedReplies
  if let ["--reply", mode] := args then return ← serveOrder mode
  if let ["--exchange", program] := args then return ← checkExchange program
  let program :: driver :: files := args
    | throw (IO.userError "usage: compatibility RULEBOOK DRIVER [VOCABULARY ...]")
  commands program driver
  files.forM verifyFile
