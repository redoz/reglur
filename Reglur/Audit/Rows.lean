import Reglur.Audit

namespace Reglur.Audit
open Lean System

/--
One stream per check, in execution order. Requirements read the same
streams in declaration order. Only the current batch needs an open file.
-/
structure Rows where
  directory : FilePath

def Rows.append (rows : Rows) (name : String) [ToJson α] (batch : Array α) : IO Unit := do
  if batch.isEmpty then return
  IO.FS.withFile (rows.directory / (name ++ ".jsonl")) .append fun file => do
    for row in batch do
      file.putStrLn (toJson row).compress
    file.flush

def Rows.visit
    (rows : Rows) (names : Array String) (expected : Nat) (consume : Nat → String → IO Unit)
    : IO Unit := do
  let mut count := 0
  for name in names do
    let path := rows.directory / (name ++ ".jsonl")
    unless ← path.pathExists do
      continue
    let file ← IO.FS.Handle.mk path .read
    repeat
      let line ← file.getLine
      if line.isEmpty then break
      unless line.endsWith "\n" do
        throw (IO.userError s!"truncated record in {name}")
      consume count line
      count := count + 1
  unless count == expected do
    throw (IO.userError s!"expected {expected} records for {names}, found {count}")

private def Rows.writeArray
    (rows : Rows) (file : IO.FS.Handle) (names : Array String) (expected : Nat)
    : IO Unit := do
  file.putStr "["
  rows.visit names expected fun i line => do
    if i > 0 then file.putStr ","
    file.putStr line
  file.putStr "]"

private def writeFields (file : IO.FS.Handle) (object : Json) (skipField : String := "")
    : IO Unit := do
  for (name, value) in (← IO.ofExcept object.getObj?).toList do
    if name != skipField then file.putStr ("," ++ (toJson name).compress ++ ":" ++ value.compress)

private def Rows.writeEntries
    [ToJson α]
    (rows : Rows) (file : IO.FS.Handle) (entries : Array α) (sources : α → Array String)
    (tally : α → Tally)
    : IO Unit := do
  file.putStr "["
  for entry in entries, i in [:entries.size] do
    if i > 0 then file.putStr ","
    file.putStr "{\"evaluations\":"
    rows.writeArray file (sources entry) (tally entry).total
    writeFields file (toJson entry) "evaluations"
    file.putStr "}"
  file.putStr "]"

def Rows.writeJson (rows : Rows) (path : FilePath) (manifest : Json) (report : Report) : IO Unit :=
  IO.FS.withFile path .write fun file => do
    file.putStr "{\"attempts\":"
    rows.writeArray file #["attempts"] report.attempts
    file.putStr ",\"checks\":"
    rows.writeEntries file report.checks (fun c => #[c.code]) (·.evaluations)
    file.putStr ",\"requirements\":"
    rows.writeEntries file report.requirements (·.selections) (·.evaluations)
    file.putStr ",\"problems\":"
    rows.writeArray file #["problems"] report.problems
    if let some evidence := report.external then
      writeFields file
        (Json.mkObj [
          ("external", toJson evidence),
          ("externalStatus", toJson evidence.status.toNat)
        ])
    let header :=
      manifest.mergeObj (Json.mkObj
        [("driverStatus", toJson report.status.toNat), ("complete", true)])
    writeFields file header
    file.putStr "}"
    file.flush

end Reglur.Audit
