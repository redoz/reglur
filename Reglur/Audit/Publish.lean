import Reglur.Html.Audit
import Reglur.Evidence

namespace Reglur.Audit
open Lean Reader System

structure Publication where
  report : Report
  data : Json
  json : String
  book : String
  audit : String

structure Options where
  selection : Selection := {}
  policy : Policy := {}
  limits : Limits := {}
  inspections : Std.HashMap Name Nat := {}
  verify : Option (Publication → Array DriverEvaluation → Except String Unit) := none

variable {Model Action Returned Announced : Type}
variable [BEq Model] [BEq Action] [ToJson Action] [ToJson Returned] [ToJson Announced]

def describePlan (plan : Plan Action) : Json :=
  let cases := plan.cases.map fun item => Json.mkObj [
    ("position", toJson item.position), ("origin", toJson item.origin), ("tags", toJson item.tags),
    ("steps", toJson item.script.steps.length), ("script", digest (toJson item.script.steps))]
  let checks := plan.checks.map fun check => Json.mkObj [
    ("code", check.code), ("key", toJson check.law.key), ("binding", toJson check.law.binding)]
  Json.mkObj [("mode", toJson plan.mode), ("cases", toJson cases), ("checks", toJson checks)]

private def write (file : FilePath) (contents : String) : IO Unit := do
  let pending := file.addExtension "pending"
  IO.FS.writeFile pending contents
  IO.FS.rename pending file

private def exportEdition (directory : FilePath) (word : String) (publication : Publication) : IO Unit := do
  IO.FS.createDirAll directory
  let staging := directory / (".reglur-" ++ word)
  IO.FS.createDir staging
  let files := [("index.html", publication.book), ("audit.html", publication.audit), ("audit.json", publication.json)]
  try
    for (name, contents) in files do
      if ← (directory / name).isDir then throw (IO.userError s!"{name} is a directory")
      IO.FS.writeFile (staging / name) contents
  catch problem =>
    IO.FS.removeDirAll staging
    throw problem
  try
    for (name, _) in files do
      let file := directory / name
      if ← file.pathExists then
        IO.FS.rename file ((staging / name).addExtension "previous")
      IO.FS.rename (staging / name) file
  catch problem =>
    for (name, _) in files do
      let file := directory / name
      let backup := (staging / name).addExtension "previous"
      unless ← (staging / name).pathExists do IO.FS.removeFile file
      if ← backup.pathExists then IO.FS.rename backup file
    IO.FS.removeDirAll staging
    throw problem
  IO.FS.removeDirAll staging

private def publish (directory : FilePath) (index : Book) (manifest : Json)
    (result : Report) (redacted : Bool) : IO Publication := do
  let companion ← try
    pure (if (← (directory / "index.pdf").metadata).type == .file then some "index.pdf" else none)
  catch _ => pure none
  let book := Reader.render index.data companion (hasAudit := true)
  let audit := page index result redacted
  let json := manifest.mergeObj (Json.mkObj [
    ("driverStatus", toJson result.status.toNat), ("requirements", toJson result.requirements),
    ("checks", toJson result.checks), ("attempts", toJson result.attempts),
    ("problems", toJson result.problems), ("complete", true)])
  return ⟨result, index.data, json.compress, book, audit⟩

private def storeScripts (book : Rulebook Model Action Returned Announced)
    (path : FilePath) (edition : Edition) (plan : Plan Action) (passes : List Pass) : IO Unit := do
  if book.decodeAction.isNone || edition.vocabulary.isNone then
    IO.eprintln "Stored replay unavailable: missing action decoder or vocabulary."
    return
  for pass in passes do
    if pass.mode == .laws && plan.checks.any (·.law.key.isNone) then
      IO.eprintln "Stored law replay unavailable: a selected check has no persistent identity."
      continue
    for item in plan.cases, attempt in pass.attempts do
      let saved ← IO.ofExcept (Replay.save edition pass.mode plan.checks item book.isFixture attempt)
      let file := path / (attempt.run ++ ".json")
      write file saved.compress
      unless attempt.ending matches .passed do IO.println s!"Replay: {file}"

def run (book : Rulebook Model Action Returned Announced) (directory : FilePath)
    (command : String) (args : Array String) (word : String) (options : Options := {}) : IO UInt32 := do
  if !book.problems.isEmpty then
    for problem in book.problems do IO.eprintln problem
    return 1
  let plan : Plan Action ← IO.ofExcept (book.plan options.selection)
  if options.policy.requireSpecific && plan.mode == .compare then
    throw (IO.userError "action-specific coverage requires laws")
  let selected := { book with laws := plan.checks.map SelectedCheck.law }
  let model := if selected.laws.isEmpty then [] else selected.modelChecks (plan.cases.map PlannedCase.script)
  let index := Book.index (← IO.ofExcept book.reportData)
  let edition ← Edition.current book.fingerprint command
  let scope := describePlan plan
  let manifest := Json.mkObj [
    ("schema", toJson 1), ("run", word), ("protocol", toJson protocol), ("edition", toJson edition),
    ("generatorVersion", field index.data "generatorVersion"), ("revision", toJson generatorRevision),
    ("catalogDigest", digest (field index.data "catalog")), ("toolchain", Lean.versionString),
    ("selection", toJson options.selection), ("plan", scope), ("planDigest", digest scope),
    ("policy", toJson options.policy), ("limits", toJson options.limits)]
  let path : FilePath := ".reglur" / "runs" / word
  IO.FS.createDirAll ".reglur/runs"
  IO.FS.createDir path
  write (path / "manifest.json") manifest.pretty
  write (path / "cases.json") (toJson plan.cases).compress
  let journal ← Evidence.Journal.create path
  let passes ← book.executePlan plan command args word options.limits journal.record
  let failed := model.any (·.broken) || passes.any (·.results.exitCode == 1)
  try
    let result ← IO.ofExcept (report book index plan passes options.inspections options.policy model)
    storeScripts book path edition plan passes
    let runs := passes.toArray.flatMap fun pass => pass.attempts.map (·.run)
    let (cursor, ranges) ← journal.verify path runs
    write (path / "index.json") (toJson ranges).compress
    let edition ← publish directory index manifest result (!options.policy.privateFields.isEmpty)
    if let some verify := options.verify then
      let positions := plan.cases.toArray.map (·.position)
      let observed := passes.toArray.flatMap fun pass => pass.attempts.zipIdx.flatMap fun (attempt, i) =>
        attempt.observations.flatMap (·.evaluations positions[i]!)
      IO.ofExcept (verify edition observed)
    exportEdition directory word edition
    write (path / "complete.json") (Json.mkObj [
      ("events", toJson cursor), ("status", toJson result.status.toNat), ("indexDigest", digest (toJson ranges)),
      ("reportDigest", toString (hash edition.json))]).compress
    IO.println (summary result.requirements)
    IO.println s!"Audit: {directory / "audit.html"} · Private records: {path}"
    return result.status
  catch problem =>
    IO.eprintln s!"Audit incomplete: {problem}"
    return if failed then 1 else 2

end Reglur.Audit
