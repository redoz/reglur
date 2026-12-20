import Second

namespace Reglur
open Lean Identity

structure Limits where
  step : Nat := 60000
  scenario : Nat := 600000
  run : Option Nat := none
  runBy : Option Nat := none

abbrev Process := IO.Process.Child {stdin := .piped, stdout := .piped}

structure Deadline where
  due : Nat

def Limits.deadline (limits : Limits) (now scenario : Nat) : Deadline :=
  let first := if now + limits.step ≤ scenario then now + limits.step else scenario
  let run := limits.runBy.getD first
  ⟨if first ≤ run then first else run⟩

def dealOut (jobs : Nat) (xs : List α) : List (List α) := Id.run do
  let n := min (max 1 jobs) xs.length
  let mut batches := Array.replicate n #[]
  for x in xs, i in [:xs.length] do
    batches := batches.modify (i % n) (·.push x)
  return batches.toList.map Array.toList

inductive Request (A : Type) where
  | start (scenario run : String)
  | perform (action : A) (thorough : Bool)
  | together (actions : List A) (thorough : Bool)
  | stop
deriving ToJson

def withBudget (request : Json) (ms : Nat) : Json := Id.run do
  let .obj obj := request | return request
  let [(key,body)] := obj.toList | return request
  return Json.mkObj [(key,body.setObjVal! "within" (toJson ms))]

def checkGreeting (ours : Option String) (reply : Json) : Except String Unit := do
  let h ← reply.getObjVal? "hello"
  unless (← h.getObjValAs? Nat "protocol") == 2 do throw "wrong protocol"
  if let some expected := ours then
    if let some actual ← fromJson? (α := Option String) (h.getObjValD "fingerprint") then
      unless actual == expected do throw "wrong fingerprint"

private def send (p : Process) (message : Json) : IO Unit := do
  p.stdin.putStrLn message.compress
  p.stdin.flush

def discardProcess (p : Process) : IO Unit := do
  if (← p.tryWait).isNone then
    try p.kill catch _ => pure ()
  discard p.wait

-- A timeout or EOF ends this process. Bad JSON is a protocol error.
private def exchange (p : Process) (message : Json) (due : Nat) : IO (Option Json) := do
  let task ← IO.asTask (do send p message; p.stdout.getLine) .dedicated
  repeat
    if let .finished ← IO.getTaskState task then break
    if (← IO.monoMsNow) > due then return none
    IO.sleep 2
  let .ok line ← IO.wait task | return none
  if line.isEmpty then return none
  return some (← IO.ofExcept (Json.parse line))

def greet (p : Process) (fingerprint : Json) (due : Nat) : IO Unit := do
  let request := Json.mkObj [("hello",Json.mkObj [("protocol",toJson (2 : Nat)),
    ("fingerprint",fingerprint)])]
  let some reply ← exchange p request due | throw (IO.userError "no greeting")
  IO.ofExcept (checkGreeting fingerprint.getStr?.toOption reply)

def prefixForRun : IO String := do
  let alphabet := "0123456789abcdefghijklmnopqrstuvwxyz".toList
  return String.ofList (← (List.range 6).mapM fun _ => do pure alphabet[← IO.rand 0 35]!)

inductive Result where
  | passed | failed | interrupted

namespace Book
variable [DecidableEq M] [DecidableEq A] [ToJson A] [ToJson R] [ToJson N]

private def shutdown (p : Process) : IO Unit := do
  send p (.str "stop")
  let due := (← IO.monoMsNow) + 1500
  while (← p.tryWait).isNone && (← IO.monoMsNow) < due do IO.sleep 5

private def request (step : Step A) (actions : Json) (within : Nat) : Json :=
  let (key,field) := if step.actions.length == 1 then ("perform","action") else ("together","actions")
  Json.mkObj [(key,Json.mkObj [(field,actions),("thorough",toJson step.thorough),("within",toJson within)])]

private def checkScript (book : Book M A R N) (laws : List Law) (p : Process)
    (title run : String) (steps : Array (Step A)) (limit : Nat) : IO (Option (Nat × String)) := do
  let ask (message : Json) := do
    let some reply ← exchange p message ((← IO.monoMsNow) + limit + 1500)
      | throw (IO.userError "no reply")
    return reply
  let started ← ask (Json.mkObj [("start",Json.mkObj [("scenario",title),("run",run),("within",toJson limit)])])
  unless started == .str "started" do throw (IO.userError "invalid start")
  let mut before := book.observers.map fun v => (v.name,v.observe book.start)
  let mut model := book.start
  let mut bindings : Bindings := []
  for step in steps, i in [:steps.size] do
    let actions := match step.actions with
      | [a] => toJson a
      | xs => toJson xs
    let answer ← ask (request step (translate run bindings actions) limit)
    let (responses,notices,after) ← IO.ofExcept (book.report step answer)
    if step.actions.any book.isFixture then
      let [(next,names)] ← IO.ofExcept (book.advanceBound run [(model,bindings)] step answer)
        | throw (IO.userError "setup disagreed")
      model := next
      bindings := names
    else
      let single := step.actions.length == 1
      let seen : Seen := ⟨if single then some actions else none,
        if single then responses[0]! else .arr responses,toJson notices,before,after⟩
      if let some (title,problem) := firstFailure laws seen then
        if let some message := problem then throw (IO.userError message)
        return some (i+1,title)
      for a in step.actions do model := (book.perform model a).model
    before := after
  return none

def checkDriver (book : Book M A R N) (cmd : String) (args : Array String)
    (limit := 60000) (only : Option String := none) : IO UInt32 := do
  let laws := book.laws.filter fun law => only.all (law.title.contains ·)
  if laws.isEmpty then return 2
  let active ← IO.mkRef (none : Option Process)
  try
    let scripts ← book.scenarios.mapM fun (title,scenario) => do
      pure (title, ← IO.ofExcept (book.record scenario))
    let token ← prefixForRun
    let mut broken := 0
    let mut kept := 0
    let mut cut := 0
    let mut count := 0
    for ((title,steps),i) in (scripts ++ book.randomScripts).zipIdx do
      if cut ≥ 3 then break
      if (← active.get).isNone then
        let p ← IO.Process.spawn {cmd,args,stdin := .piped,stdout := .piped}
        active.set (some p)
        greet p (book.file.getObjValD "fingerprint") ((← IO.monoMsNow) + limit)
      let some p ← active.get | return 2
      let run := s!"{token}-L{i+1}"
      try
        match ← book.checkScript laws p title run steps limit with
        | none =>
          count := count + steps.size
          kept := kept + 1
        | some (atStep,law) =>
          IO.println s!"BROKEN  {title}   (run {run})\n      step {atStep} of {steps.size}\n      the law: {law}"
          count := count + atStep
          broken := broken + 1
      catch e =>
        IO.println s!"CUT SHORT  {title}\n      {e}"
        cut := cut + 1
        discardProcess p
        active.set none
    if let some p ← active.get then shutdown p
    IO.println s!"{kept} kept every law, {broken} broke one, {cut} cut short, {count} steps carried out"
    return if broken > 0 then 1 else if cut > 0 then 2 else 0
  catch e =>
    IO.eprintln e
    return 2
  finally
    if let some p ← active.get then discardProcess p

def replay (book : Book M A R N) (p : Process) (title run : String)
    (steps : Array (Step A)) (stepLimit endTime : Nat)
    (onHit : Nat → String → IO Unit := fun _ _ => pure ())
    (attempt : IO Unit := pure ()) : IO Result := do
  let ask (payload : Json) := do
    let now ← IO.monoMsNow
    let due := (Limits.deadline { step := stepLimit } now endTime).due
    exchange p (withBudget payload (due - now)) (due + 1500)
  let some started ← ask (toJson (Request.start title run : Request A))
    | return .interrupted
  unless started == .str "started" do throw (IO.userError "invalid start")
  let mut alternatives := [(book.start, ([] : Bindings))]
  for step in steps, index in [:steps.size] do
    let message := match step.actions with
      | [a] => Request.perform a step.thorough
      | xs => Request.together xs step.thorough
    let requests : List Json := alternatives.map fun (_,names) => Identity.translate run names (toJson message)
    let [payload] := requests.eraseDups | throw (IO.userError "ambiguous request")
    attempt
    let some reply ← ask payload
      | return .interrupted
    alternatives ← IO.ofExcept (book.advanceBound run alternatives step reply)
    unless step.actions.any book.isFixture do
      let body := reply.getObjValD (if step.actions.length == 1 then "performed" else "performedTogether")
      if let .ok hits := body.getObjValAs? (List String) "reached" then
        for hit in hits do onHit (index+1) hit
    if alternatives.isEmpty then return .failed
  return .passed

structure Totals where
  passed : Nat := 0
  failed : Nat := 0
  interrupted : Nat := 0
  skipped : Nat := 0
  steps : Nat := 0
deriving ToJson

private abbrev Job (A : Type) := (String × Array (Step A)) × Nat

private def worker (book : Book M A R N) (cmd : String) (args : Array String)
    (limits : Limits) (endRun : Option Nat) (prefixText : String)
    (batch : Array (Job A)) : IO Totals := do
  let active ← IO.mkRef (none : Option Process)
  let attempts ← IO.mkRef 0
  try
    let mut passed := 0
    let mut failures := 0
    let mut interrupted := 0
    let mut consecutive := 0
    for ((title,steps),i) in batch do
      let now ← IO.monoMsNow
      if consecutive ≥ 3 || endRun.any (· < now) then break
      if (← active.get).isNone then
        let p ← IO.Process.spawn {cmd,args,stdin := .piped,stdout := .piped}
        active.set (some p)
        greet p (book.file.getObjValD "fingerprint") ((← IO.monoMsNow) + limits.step)
      let some p ← active.get | throw (IO.userError "missing worker process")
      let number := toString (i+1)
      let run := prefixText ++ "-" ++ String.ofList (List.replicate (3-number.length) '0') ++ number
      let endScenario := (← IO.monoMsNow) + limits.scenario
      match ← book.replay p title run steps limits.step (min endScenario (endRun.getD endScenario))
          (attempt := attempts.modify (· + 1)) with
      | .interrupted =>
        interrupted := interrupted + 1
        consecutive := consecutive + 1
        discardProcess p
        active.set none
      | .failed => failures := failures + 1; consecutive := 0
      | .passed => passed := passed + 1; consecutive := 0
    if let some p ← active.get then shutdown p
    return ⟨passed,failures,interrupted,batch.size - passed - failures - interrupted,← attempts.get⟩
  finally
    if let some p ← active.get then discardProcess p

def runDriver (book : Book M A R N) (cmd : String) (args : Array String)
    (limits : Limits := {}) (only : Option String := none) (jobs := 1)
    (summary : Totals → IO Unit := fun _ => pure ()) : IO UInt32 := do
  try
    let scripts ← book.scenarios.mapM fun (title,scenario) => do
      pure (title, ← IO.ofExcept (book.record scenario))
    let selected := (scripts ++ book.randomScripts).zipIdx.filter fun ((title,_),_) => only.all (title.contains ·)
    if selected.isEmpty then return 2
    let batches := dealOut jobs selected
    let token ← prefixForRun
    let now ← IO.monoMsNow
    let endRun := limits.run.map (now + ·)
    let tasks ← batches.mapM fun batch =>
      IO.asTask (book.worker cmd args limits endRun token batch.toArray) .dedicated
    -- Join every worker before propagating a protocol error from any one.
    let results ← tasks.mapM fun task => do pure (← IO.wait task)
    let mut total : Totals := {}
    for result in results do
      let part ← IO.ofExcept result
      total := ⟨total.passed + part.passed, total.failed + part.failed,
        total.interrupted + part.interrupted, total.skipped + part.skipped, total.steps + part.steps⟩
    summary total
    return if total.failed > 0 then 1 else if total.interrupted + total.skipped > 0 then 2 else 0
  catch e =>
    IO.eprintln e
    return 2

end Book
end Reglur
