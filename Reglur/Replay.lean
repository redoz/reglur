import Reglur.Reach
import Reglur.Runner

namespace Reglur
open Lean

/-- Build provenance supplied by the caller, independent of the launcher executable. -/
structure Implementation where
  revision? : Option String := none
  dependencyDigest? : Option String := none
deriving ToJson, FromJson, DecidableEq

def Implementation.validate (implementation : Implementation) : Except String Unit := do
  if implementation.revision?.any (·.trimAscii.isEmpty) then throw "blank implementation revision"
  if implementation.dependencyDigest?.any (·.trimAscii.isEmpty) then throw "blank dependency digest"

/--
Snapshot the executable that contains the checked book. Revisions alone
cannot identify local builds. These fingerprints detect drift, not forgery.
-/
structure Edition where
  vocabulary : Option String
  book : String
  driver : Option String
  implementation? : Option Implementation := none
deriving ToJson, FromJson, DecidableEq

def Edition.current
    (fingerprint : Option String) (command : String) (implementation : Implementation := {})
    : IO Edition := do
  IO.ofExcept implementation.validate
  let identify := fun path => do pure (toString (hash (← IO.FS.readBinFile path)))
  let book ← identify (← IO.appPath)
  let driver ← try pure (some (← identify command)) catch _ => pure none
  return ⟨fingerprint, book, driver, if implementation == {} then none else some implementation⟩

def digest (value : Json) := toString (hash value.compress)

structure Attempt where
  run : String
  observations : Array StepObservation
  ending : Ending
deriving ToJson

structure Pass where
  mode : Mode
  attempts : Array Attempt
  results : Results

variable {Model Action Returned Announced : Type}
variable [BEq Model] [ToJson Action] [ToJson Returned] [ToJson Announced]

def Plan.modes (plan : Plan Action) : List Mode :=
  if plan.mode == .both then [.compare, .laws] else [plan.mode]

def Plan.judgment (plan : Plan Action) (mode : Mode) : Judgment :=
  if mode == .compare then .compare else .laws (plan.checks.map (·.law))

def PlannedCase.runName (item : PlannedCase Action) (word : String) (mode : Mode) : String :=
  let tag := if mode == .laws then "L" else "C"
  s!"{word}-{tag}{item.position}"

def Plan.scriptsFor (plan : Plan Action) (word : String) (mode : Mode) :=
  plan.cases.map fun item => (item.script, item.runName word mode)

def Rulebook.executePlan
    (book : Rulebook Model Action Returned Announced) (plan : Plan Action) (command : String)
    (args : Array String) (word : String)
    (limits : Limits := {}) (record : Recorder := fun _ => pure ())
    : IO (List Pass) := do
  let mut passes := []
  for mode in plan.modes do
    let attempts ← IO.mkRef #[]
    let steps ← IO.mkRef #[]
    let results ←
      book.runAll command args (plan.scriptsFor word mode) limits (plan.judgment mode)
        (record := fun event => do
          record event
          match event with
          | .observed step => steps.modify (·.push step)
          | .ended run ending =>
            let observed ← steps.swap #[]
            attempts.modify (·.push ⟨run, observed, ending⟩)
          | _ => pure ())
    passes := ⟨mode, ← attempts.get, results⟩ :: passes
  return passes.reverse

namespace Replay

inductive Signature where
  | passed
  | mismatch (step : Nat) (observer : Option String) (channel : String)
  | violation (step : Nat) (key : String)
  | interrupted (step : Nat)
deriving ToJson, FromJson, DecidableEq

def signature (keys : List String) (attempt : Attempt) : Except String Signature := do
  match attempt.ending with
  | .passed => return .passed
  | .failed f => return .mismatch f.step f.mismatch.observer f.mismatch.what
  | .cutShort c => return .interrupted c.step
  | .broken b =>
    let some event := attempt.observations.back?
      | throw "missing law observation"
    let some (i, .broken) := event.checks.results.back?
      | throw "missing violation"
    let some key := keys[i]?
      | throw "unknown law"
    return .violation b.step key

structure Recording where
  codec : Nat
  edition : Edition
  mode : Mode
  checks : List String
  item : PlannedCase Json
  setup : List Bool
  outcome : Signature
deriving ToJson, FromJson

def save
    (edition : Edition) (mode : Mode) (checks : List SelectedCheck) (item : PlannedCase Action)
    (isFixture : Action → Bool) (attempt : Attempt)
    : Except String Json := do
  let keys ←
    if mode == .compare then
      pure []
    else
      checks.mapM fun c => do
        let some key := c.law.key
          | throw s!"{c.code} has no persistent identity"
        return key
  let setup := item.script.steps.map (·.actions.any isFixture)
  let recording : Recording :=
    ⟨1, edition, mode, keys, ← fromJson? (toJson item), setup, ← signature keys attempt⟩
  let payload := toJson recording
  return Json.mkObj [("recording", payload), ("digest", digest payload)]

def load
    (book : Rulebook Model Action Returned Announced) (current : Edition) (file : Json)
    (againstCurrent : Bool)
    : Except String (Recording × Plan Action) := do
  let payload ← file.getObjVal? "recording"
  unless file.getObjValD "digest" == .str (digest payload) do
    throw "recording digest mismatch"
  let saved : Recording ← fromJson? payload
  unless saved.codec == 1 && sameJson payload (toJson saved) do
    throw "unsupported recording"
  if let some implementation := saved.edition.implementation? then
    implementation.validate
    if implementation == {} then throw "empty implementation identity"
  unless current.vocabulary.isSome && saved.edition.vocabulary == current.vocabulary do
    throw "incompatible vocabulary"
  unless againstCurrent || saved.edition.implementation? == current.implementation? do
    throw "implementation revision or dependency digest changed; supply the recorded values or use \
      --against-current"
  unless againstCurrent || saved.edition == current do
    throw "edition changed; use --against-current"
  let some decode := book.decodeAction
    | throw "this book has no recorded action decoder"
  let item : PlannedCase Action ←
    letI : FromJson Action := ⟨decode⟩
    fromJson? (toJson saved.item)
  unless item.position > 0 && sameJson (toJson item) (toJson saved.item) do
    throw "logical actions did not round-trip"
  for step in item.script.steps do
    if step.actions.isEmpty || (step.isTogether && step.actions.any book.isFixture) then
      throw "invalid group in saved script"
  unless saved.setup == item.script.steps.map (·.actions.any book.isFixture) do
    throw "setup changed"
  if saved.mode == .both || (saved.mode == .compare) != saved.checks.isEmpty then
    throw "invalid replay mode"
  let valid := fun n => n > 0 && n <= item.script.steps.length
  match saved.outcome with
  | .passed => pure ()
  | .interrupted n =>
    unless n == 0 || valid n do
      throw "invalid interruption step"
  | .mismatch n _ _ =>
    unless saved.mode == .compare && valid n do
      throw "invalid comparison step"
  | .violation n key =>
    unless valid n && saved.checks.contains key && saved.setup[n - 1]? == some false do
      throw "invalid violation"
  unless saved.checks.eraseDups == saved.checks do
    throw "duplicate recorded check"
  let checks ← if saved.checks.isEmpty then pure [] else checkSelection book.laws saved.checks
  let ordered ←
    saved.checks.mapM fun key => do
      let some check := checks.find? (·.law.key == some key)
        | throw s!"missing check: {key}"
      return check
  return (saved, ⟨saved.mode, [item], ordered⟩)

def Signature.atStep (original : Signature) (step : Nat) : Option Signature :=
  match original with
  | .mismatch _ observer channel => some (.mismatch step observer channel)
  | .violation _ key => some (.violation step key)
  | _ => none

/-- Try deleting whole steps, retaining the final one and restarting after each deletion. -/
def reduceSteps (steps : List α) (reproduces : List α → IO Bool) : IO (List α) := do
  let mut best := steps
  let mut index := 0
  while index + 1 < best.length do
    let candidate := best.eraseIdx index
    if ← reproduces candidate then
      best := candidate
      index := 0
    else
      index := index + 1
  return best

private def reduceFailure
    (book : Rulebook Model Action Returned Announced) (plan : Plan Action) (saved : Recording)
    (command : String) (args : Array String) (word : String)
    : IO Unit := do
  let [item] := plan.cases
    | throw (IO.userError "expected one recorded case")
  let (step, reason) ←
    match saved.outcome with
    | .mismatch n observer channel => pure (n, s!"{observer.getD "comparison"}: {channel}")
    | .violation n key => pure (n, s!"violation of {key}")
    | _ => throw (IO.userError "reduction requires a recorded disagreement")
  let trials ← IO.mkRef 0
  let steps ←
    reduceSteps (item.script.steps.take step) fun steps => do
      let number ← trials.modifyGet fun n => (n + 1, n + 1)
      let candidate := { item with script.steps := steps }
      let trial := { plan with cases := [candidate] }
      let [pass] ← book.executePlan trial command args s!"{word}-r{number}"
        | return false
      let #[attempt] := pass.attempts
        | return false
      let some expected := saved.outcome.atStep steps.length
        | return false
      return (signature saved.checks attempt).toOption == some expected
  IO.println s!"{reason}: {steps.length} of {step} steps retained after {← trials.get} trials."
  IO.println (book.writeRequests reason steps)

def run
    (book : Rulebook Model Action Returned Announced) (file command : String) (args : Array String)
    (word : String) (againstCurrent : Bool) (tries : Nat)
    (implementation : Implementation := {}) (reduce := false)
    : IO UInt32 := do
  let current ← Edition.current book.fingerprint command implementation
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let (saved, plan) ← IO.ofExcept (load book current json againstCurrent)
  if reduce && (saved.outcome.atStep 1).isNone then
    throw (IO.userError "reduction requires a recorded disagreement")
  IO.println s!"Recorded: {(toJson saved.edition).compress}\
    \nCurrent: {(toJson current).compress}"
  if againstCurrent then IO.println "Regression check against the current edition."
  IO.println
    "Replaying logical steps. Scenario assertions and the original schedule are not replayed."
  let mut completed := []
  let mut status := 0
  for i in [:tries] do
    let [pass] ← book.executePlan plan command args s!"{word}-{i}"
      | throw (IO.userError "missing replay")
    let result := pass.results
    for problem in result.problems do
      IO.eprintln problem
    for cut in result.cutShort do
      IO.eprintln cut.describe
    for broken in result.broken do
      IO.println broken.describe
    for failure in result.failures do
      IO.println failure.describe
    if result.exitCode == 1 then
      status := 1
    else if status == 0 && result.exitCode == 2 then
      status := 2
    let some attempt := pass.attempts[0]?
      | continue
    if attempt.ending matches .cutShort _ then continue
    if saved.mode == .laws && result.applied.isEmpty then
      if status == 0 then status := 2
      continue
    completed := ((← IO.ofExcept (signature saved.checks attempt)) == saved.outcome) :: completed
  if reduce && completed == List.replicate tries true && tries > 0 then
    reduceFailure book plan saved command args word
  IO.println (match completed.eraseDups with
    | [] => "could not run"
    | [true] => "reproduced"
    | [false] => "different outcome"
    | _ => "intermittent")
  return status

end Replay
end Reglur
