import Lean
import Lean.Fmt
import Lean.Util.LakePath

open Lean
open System (FilePath)

/-- Resolve the file in its own Lake package, including local imports and syntax extensions. -/
def setupFile (file : FilePath) : IO ModuleSetup := do
  let root ← IO.currentDir
  -- Reject paths outside the checkout before asking Lake to load any project.
  let _ ← moduleNameOfFileName file (some root)
  let mut dir := file.parent.getD root
  while !(← (dir / "lakefile.toml").pathExists) do
    let some parent := dir.parent
      | throw (IO.userError s!"No Lake package for {file}")
    dir := parent
  let lake ← determineLakePath
  let result ←
    IO.Process.output {
      cmd := lake.toString
      args := #["-d", dir.toString, "setup-file", file.toString]
    }
  if result.exitCode != 0 then throw (IO.userError result.stderr)
  let setup : ModuleSetup ← IO.ofExcept (Json.parse result.stdout >>= fromJson?)
  setup.dynlibs.forM loadDynlib
  return setup

/-- Use the same formatter as Lean's `textDocument/formatting` handler. -/
unsafe def formatSource (file : FilePath) (setup : ModuleSetup) (source : String) : IO String := do
  let input := Parser.mkInputContext source file.toString
  enableInitializersExecution
  let snap ←
    Language.Lean.process
      (fun header =>
        pure <| .ok {
          mainModuleName := setup.name
          package? := setup.package?
          imports := setup.imports?.getD header.imports
          importArts := setup.importArts
          plugins := setup.plugins
          isModule := header.isModule
          opts := setup.options.toOptions
        })
      none { input with }
  if ← (Language.toSnapshotTree snap).runAndReport {} then
    throw (IO.userError s!"Could not elaborate {file}")
  -- The commands between `rules for` and `end rules` are separate top-level
  -- commands to Lean. Formatting them independently loses their block indentation.
  if (Language.Lean.moduleData snap).get.cmdData.any (·.stx.isOfKind `Reglur.Syntax.rulesFor) then
    throw (IO.userError s!"Formatting `rules for` blocks is unsupported: {file}")
  match ← Fmt.fileMain snap with
  | .error e => throw (IO.userError s!"{file}: {e}")
  | .ok text => return text

unsafe def formatFile (path : String) (check : Bool) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let file ← IO.FS.realPath path
  unless file.extension == some "lean" do
    throw (IO.userError s!"Expected a Lean file: {path}")
  let setup ← setupFile file
  let source ← IO.FS.readFile file
  let text ← formatSource file setup source
  if source.crlfToLf == text then return 0
  if check then
    IO.eprintln s!"Needs formatting: {path}"
    return 1
  if (← formatSource file setup text) != text then
    throw (IO.userError s!"Formatting did not converge: {path}")
  if (← IO.FS.readFile file) != source then
    throw (IO.userError s!"File changed during formatting: {path}")
  IO.FS.writeFile file (if source.contains "\r\n" then text.replace "\n" "\r\n" else text)
  IO.println s!"Formatted {path}"
  return 0

unsafe def main (args : List String) : IO UInt32 := do
  let check := args.head? == some "--check"
  let files := if check then args.drop 1 else args
  if files.isEmpty then
    IO.eprintln "Usage: lake exe fmt [--check] FILE.lean ..."
    return 2
  if let [file] := files then return ← formatFile file check
  -- Lean retains imported modules for the lifetime of the process. Give each
  -- file its own environment, particularly when crossing package boundaries.
  let cmd := (← IO.appPath).toString
  let mut status := 0
  for file in files do
    let args := if check then #["--check", file] else #[file]
    let child ← IO.Process.spawn { cmd, args }
    status := max status (← child.wait)
  return status
