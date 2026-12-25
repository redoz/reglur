import Reglur.Html.Audit
import Reglur.Evidence

namespace Reglur.Audit
open Lean Reader System

structure Publication where
  report : Report
  data : Json
  directory : FilePath

structure Options where
  selection : Selection := {}
  implementation : Implementation := {}
  policy : Policy := {}
  limits : Limits := {}
  inspections : Std.HashMap Name Nat := {}
  external : Option External := none
  observe : Nat → StepObservation → IO Unit := fun _ _ => pure ()
  verify : Publication → IO Unit := fun _ => pure ()

variable {Model Action Returned Announced : Type}
variable [BEq Model] [BEq Action] [ToJson Action] [ToJson Returned] [ToJson Announced]

def describePlan (plan : Plan Action) : Json :=
  let cases :=
    plan.cases.map fun item =>
      Json.mkObj [
        ("position", toJson item.position), ("origin", toJson item.origin),
        ("tags", toJson item.tags),
        ("steps", toJson item.script.steps.length), ("script", digest (toJson item.script.steps))
      ]
  let checks :=
    plan.checks.map fun check =>
      Json.mkObj
        [("code", check.code), ("key", toJson check.law.key), ("binding", toJson check.law.binding)]
  Json.mkObj [("mode", toJson plan.mode), ("cases", toJson cases), ("checks", toJson checks)]

private def write (file : FilePath) (contents : String) : IO Unit := do
  let pending := file.addExtension "pending"
  IO.FS.writeFile pending contents
  IO.FS.rename pending file

private def exportEdition (directory : FilePath) (word : String) (prepare : FilePath → IO String)
    : IO String := do
  IO.FS.createDirAll directory
  let staging := directory / (".reglur-" ++ word)
  IO.FS.createDir staging
  let files := ["index.html", "audit.html", "audit.json"]
  let checksum ←
    try
      for name in files do
        if ← (directory / name).isDir then throw (IO.userError s!"{name} is a directory")
      prepare staging
    catch problem =>
      IO.FS.removeDirAll staging
      throw problem
  try
    for name in files do
      let file := directory / name
      if ← file.pathExists then
        IO.FS.rename file ((staging / name).addExtension "previous")
      IO.FS.rename (staging / name) file
  catch problem =>
    for name in files do
      let file := directory / name
      let backup := (staging / name).addExtension "previous"
      unless ← (staging / name).pathExists do
        IO.FS.removeFile file
      if ← backup.pathExists then IO.FS.rename backup file
    IO.FS.removeDirAll staging
    throw problem
  IO.FS.removeDirAll staging
  return checksum

def reportDigest (path : FilePath) : IO String := do
  let file ← IO.FS.Handle.mk path .read
  let mut checksum := 0
  repeat
    let bytes ← file.read 65536
    if bytes.isEmpty then break
    checksum := mixHash checksum (hash bytes)
  return toString checksum

private structure Progress where
  rows : Rows
  checks : IO.Ref (Array CheckScope)
  problems : IO.Ref Nat
  runs : IO.Ref (Array String)
  failed : IO.Ref Bool

private def Progress.problem (p : Progress) (reason : String) : IO Unit := do
  p.rows.append "problems" #[reason]
  p.problems.modify (· + 1)

private def Progress.save (p : Progress) (batch : AttemptReport) : IO Unit := do
  p.rows.append "attempts" #[batch.attempt]
  for check in batch.checks, evaluations in batch.evaluations do
    p.rows.append check.code evaluations
  for reason in batch.problems do
    p.problem reason
  p.checks.set batch.checks

private def runPass
    (book : Rulebook Model Action Returned Announced) (plan : Plan Action) (command : String)
    (args : Array String) (word : String) (options : Options) (path : FilePath) (edition : Edition)
    (journal : Evidence.Journal) (p : Progress) (mode : Mode)
    : IO Unit := do
  let selected := plan.checks.toArray
  let privateData := !options.policy.privateFields.isEmpty
  let decodable := book.decodeAction.isSome && edition.vocabulary.isSome
  let identified := mode == .compare || selected.all (·.law.key.isSome)
  if !decodable then
    IO.eprintln "Stored replay unavailable: missing action decoder or vocabulary."
  else if !identified then
    IO.eprintln "Stored law replay unavailable: a selected check has no persistent identity."
  let remaining ← IO.mkRef plan.cases
  let steps ← IO.mkRef #[]
  let collect := fun (_ : Nat) (event : StepObservation) => steps.modify (·.push event)
  let summary ←
    book.runEach command args (plan.scriptsFor word mode) options.limits (plan.judgment mode)
      collect journal.record
      fun _ ending => do
        if ending matches .failed _ | .broken _ then p.failed.set true
        let item :: rest ← remaining.get
          | throw (IO.userError "unexpected case outcome")
        remaining.set rest
        let attempt : Attempt := ⟨item.runName word mode, ← steps.swap #[], ending⟩
        p.runs.modify (·.push attempt.run)
        if decodable && identified then
          let saved ← IO.ofExcept (Replay.save edition mode plan.checks item book.isFixture attempt)
          let file := path / (attempt.run ++ ".json")
          write file saved.compress
          unless ending matches .passed do
            IO.println s!"Replay: {file}"
        for event in attempt.observations do
          options.observe item.position event
        p.save (← IO.ofExcept (describeAttempt book options.policy selected (← p.checks.get) mode
          item attempt))
  for reason in summary.problems do
    p.problem (if privateData then "Driver error" else reason)
  let pending ← remaining.get
  unless pending.length == summary.notRun do
    throw (IO.userError "missing case outcome")
  if summary.notRun > 0 then
    let reason := if privateData then none else summary.stopped
    p.problem s!"{summary.notRun} cases not started: {reason.getD "execution stopped"}"
    for item in pending do
      p.rows.append "attempts" #[notStarted item mode reason]

def run
    (book : Rulebook Model Action Returned Announced) (directory : FilePath) (command : String)
    (args : Array String) (word : String)
    (options : Options := {})
    : IO UInt32 := do
  if !book.problems.isEmpty then
    for problem in book.problems do
      IO.eprintln problem
    return 1
  let plan : Plan Action ← IO.ofExcept (book.plan options.selection)
  if (options.policy.requireSpecific || options.policy.requireGroup) && plan.mode == .compare then
    throw (IO.userError "specific coverage requires laws")
  let index := Book.index (← IO.ofExcept book.reportData)
  IO.ofExcept (options.policy.validate index)
  if let some evidence := options.external then
    IO.ofExcept (evidence.validate index)
  let edition ← Edition.current book.fingerprint command options.implementation
  let scope := describePlan plan
  let manifest :=
    Json.mkObj [
      ("schema", toJson 1), ("run", word), ("protocol", toJson protocol),
      ("edition", toJson edition),
      ("generatorVersion", field index.data "generatorVersion"),
      ("revision", toJson generatorRevision),
      ("catalogDigest", digest (field index.data "catalog")), ("toolchain", Lean.versionString),
      ("selection", toJson options.selection), ("plan", scope), ("planDigest", digest scope),
      ("policy", toJson options.policy), ("limits", toJson options.limits)
    ]
  let path : FilePath := ".reglur" / "runs" / word
  IO.FS.createDirAll ".reglur/runs"
  IO.FS.createDir path
  write (path / "manifest.json") manifest.pretty
  IO.FS.withFile (path / "cases.json") .write fun file => do
    file.putStr "["
    for item in plan.cases, i in [:plan.cases.length] do
      if i > 0 then file.putStr ","
      file.putStr (toJson item).compress
    file.putStr "]"
    file.flush
  let journal ← Evidence.Journal.create path
  let rows : Rows := ⟨path / "rows"⟩
  let p : Progress :=
    ⟨rows, ← IO.mkRef (scopes book plan), ← IO.mkRef 0, ← IO.mkRef #[], ← IO.mkRef false⟩
  let redacted := !options.policy.privateFields.isEmpty
  IO.FS.createDir rows.directory
  try
    let selected := { book with laws := plan.checks.map SelectedCheck.law }
    unless selected.laws.isEmpty do
      for item in plan.cases do
        let model := selected.checkModel item.script
        if model.broken then p.failed.set true
        if let some reason := model.problem then
          p.problem s!"{item.code}, model: {if redacted then "details withheld" else reason}"
    for mode in plan.modes do
      runPass book plan command args word options path edition journal p mode
    let checks ← p.checks.get
    for check in checks do
      if check.selected.isSome && check.evaluations.readable == 0 then
        p.problem s!"{check.code}: no readable result. {check.description}."
    let attempts := plan.cases.length * plan.modes.length
    let result ←
      IO.ofExcept (report index options.inspections checks attempts (← p.problems.get)
        (← p.failed.get))
    for requirement in result.requirements do
      if let some reason := options.policy.missing requirement then p.problem reason
    let result := { result with problems := ← p.problems.get, external := options.external }
    let (cursor, ranges) ← journal.verify path (← p.runs.get)
    write (path / "index.json") (toJson ranges).compress
    let checksum ←
      exportEdition directory word fun staging => do
        let companion ←
          try
            pure
              (if (← (directory / "index.pdf").metadata).type == .file then
                 some "index.pdf"
               else
                 none)
          catch _ =>
            pure none
        IO.FS.writeFile (staging / "index.html")
          (Reader.render index.data companion (hasAudit := true))
        rows.writeJson (staging / "audit.json") manifest result
        rows.writePage (staging / "audit.html") index result redacted options.implementation
        options.verify ⟨result, index.data, staging⟩
        reportDigest (staging / "audit.json")
    write (path / "complete.json")
      (Json.mkObj [
        ("events", toJson cursor), ("status", toJson result.exitCode.toNat),
        ("indexDigest", digest (toJson ranges)),
        ("reportDigest", checksum), ("reportDigestAlgorithm", "lean-mixHash-65536")
      ]).compress
    IO.println (summary result.requirements)
    IO.println s!"Audit: {directory / "audit.html"} · Private records: {path}"
    if let some evidence := result.external then IO.println evidence.summary
    return result.exitCode
  catch problem =>
    IO.eprintln s!"Audit incomplete: {problem}"
    return if (← p.failed.get) || options.external.any (·.status == 1) then 1 else 2
  finally
    IO.FS.removeDirAll rows.directory

end Reglur.Audit
