import Reglur.Runner
import Reglur.Reach
import Reglur.Explore
import Reglur.Hold
import Reglur.Report

/-!
# The command line every rulebook gets

    <rulebook> list
    <rulebook> chapters
    <rulebook> report FILE
    <rulebook> report --typst FILE
    <rulebook> run [--only TEXT] [--jobs N] [--step-seconds N] [--scenario-seconds N]
                   [--run-seconds N] DRIVER [DRIVER ARGUMENTS...]
    <rulebook> reach [--everything] [--models N] [--draws N]
    <rulebook> reach [--tries N] [--places FILE] --with DRIVER [DRIVER ARGUMENTS...]
    <rulebook> laws
    <rulebook> laws [--only TEXT] DRIVER [DRIVER ARGUMENTS...]
    <rulebook> vocabulary [FILE]
    <rulebook> vocabulary --check FILE

Still to build:

* When a random scenario fails, searching for a shorter one that still fails.
* Reporting what the scenarios cover.
-/

namespace Reglur

open Lean

variable {Model Action Returned Announced : Type}
variable [BEq Model] [BEq Action] [ToJson Action] [ToJson Returned] [ToJson Announced]

structure RunOptions where
  only : Option String := none
  jobs : Nat := 1
  /-- How long one step may take to answer. -/
  stepSeconds : Nat := 60
  /-- How long one scenario may take. -/
  scenarioSeconds : Nat := 600
  /-- How long the whole run may take, if there is a limit. -/
  runSeconds : Option Nat := none

/-- Split a list into `count` lists of nearly equal length, dealing it out like cards. -/
def dealOut {α : Type} (count : Nat) (items : List α) : List (List α) :=
  (List.range count).map fun hand =>
    (items.zipIdx.filter fun (_, index) => index % count == hand).map (·.1)

/-- A few letters and digits picked at random, to set one run of the tool
apart from every other. -/
def randomWord (length : Nat := 6) : IO String := do
  let letters := "abcdefghijklmnopqrstuvwxyz0123456789".toList
  let mut word := ""
  for _ in [0:length] do
    word := word.push (letters.getD (← IO.rand 0 (letters.length - 1)) 'x')
  return word

/-- Give each script the text that sets its run apart: the word for this run
of the tool, then the script's place among all the rulebook's scripts. -/
def numbered {Action : Type} (word : String) (scripts : List (Script Action)) :
    List (Script Action × String) :=
  scripts.zipIdx.map fun (script, index) =>
    let place := toString (index + 1)
    (script, s!"{word}-{"".pushn '0' (3 - place.length)}{place}")

/-- Say which scenarios the rules themselves do not meet. True when there are none. -/
def Rulebook.rulesMeetScenarios (book : Rulebook Model Action Returned Announced) : IO Bool := do
  for problem in book.problems do
    IO.eprintln s!"{problem}\n"
  return book.problems.isEmpty

def Rulebook.showChapters (book : Rulebook Model Action Returned Announced) : IO UInt32 := do
  IO.println book.name
  for c in book.chapters do
    let depth := (book.chapters.filter fun parent =>
      parent.name != c.name && parent.name.isPrefixOf c.name).length
    let indent := "".pushn ' ' (2 * (depth + 1))
    IO.println s!"{indent}{c.title} ({c.name})"
    unless c.description.isEmpty do IO.println s!"{indent}  {c.description}"
    unless c.references.isEmpty do
      IO.println s!"{indent}  references: {String.intercalate ", " (c.references.map toString)}"
  return 0

def Rulebook.list (book : Rulebook Model Action Returned Announced) : IO UInt32 := do
  for script in book.scripts do
    IO.println s!"{script.name} ({script.steps.length} steps)"
  return if ← book.rulesMeetScenarios then 0 else 2

def Rulebook.run (book : Rulebook Model Action Returned Announced) (options : RunOptions)
    (command : String) (arguments : Array String) : IO UInt32 := do
  if !(← book.rulesMeetScenarios) then
    IO.eprintln "the rules do not meet the scenarios above, so nothing was run"
    return 2
  let every := numbered (← randomWord) book.scripts
  let scripts := match options.only with
    | none => every
    | some text => every.filter fun (script, _) => (script.name.splitOn text).length > 1
  if scripts.isEmpty then
    IO.eprintln "no scenarios to run"
    return 2
  let began ← IO.monoMsNow
  let limits : Limits :=
    { step := options.stepSeconds * 1000, scenario := options.scenarioSeconds * 1000,
      runBy := options.runSeconds.map fun seconds => began + seconds * 1000 }
  let hands := (dealOut (max 1 options.jobs) scripts).filter (!·.isEmpty)
  let running ← hands.mapM fun hand =>
    IO.asTask (prio := .dedicated) (runAll book command arguments hand limits)
  let mut results : Results := {}
  let mut interrupted := false
  for task in running do
    match ← IO.wait task with
    | .ok finished => results := results.merge finished
    | .error problem =>
      IO.eprintln s!"the run was cut short: {problem}"
      interrupted := true
  let seconds := ((← IO.monoMsNow) - began) / 1000
  for failure in results.failures do
    IO.println failure.describe
    IO.println ""
  for cut in results.cutShort do
    IO.println cut.describe
    IO.println ""
  if interrupted then return 2
  -- Scenarios that could not be finished are only mentioned when there are some.
  let unfinished :=
    (if results.cutShort.isEmpty then "" else s!"{results.cutShort.size} cut short, ") ++
    (if results.notRun == 0 then "" else s!"{results.notRun} not run, ")
  IO.println (s!"rulebook \"{book.name}\": {scripts.length} scenarios, " ++
    s!"{results.passed} passed, {results.failures.size} failed, {unfinished}" ++
    s!"{results.steps} steps carried out ({seconds}s)")
  -- A failure is a verdict. A scenario that could not be finished is not one.
  return if !results.failures.isEmpty then 1
    else if !results.cutShort.isEmpty || results.notRun > 0 then 2
    else 0

/-- Write out the rulebook's vocabulary, for the tools that write drivers. -/
def Rulebook.writeVocabulary (book : Rulebook Model Action Returned Announced)
    (file : Option String) : IO UInt32 := do
  let some text := book.vocabulary
    | IO.eprintln "this rulebook has no vocabulary: it was not made with `declare_rulebook`"
      return 2
  let .ok vocabulary := Json.parse text
    | IO.eprintln "this rulebook's vocabulary is not JSON"
      return 2
  match file with
  | some file => IO.FS.writeFile file (vocabulary.pretty ++ "\n")
  | none => IO.println vocabulary.pretty
  return 0

/-- Check that a vocabulary file says what the rulebook says now. For a build
server: a stale file means the drivers were built from an old vocabulary. -/
def Rulebook.checkVocabulary (book : Rulebook Model Action Returned Announced)
    (file : String) : IO UInt32 := do
  let some text := book.vocabulary
    | IO.eprintln "this rulebook has no vocabulary: it was not made with `declare_rulebook`"
      return 2
  let written ← try IO.FS.readFile file catch problem =>
    IO.eprintln s!"{file} could not be read: {problem}"
    return 2
  match Json.parse text, Json.parse written with
  | .ok current, .ok onDisk =>
    if sameJson current onDisk then return 0
    IO.eprintln s!"{file} is out of date: write it out again with `vocabulary {file}`, and rebuild the drivers"
    return 1
  | _, _ =>
    IO.eprintln s!"{file} is not a vocabulary file"
    return 1

def usage : String :=
  "usage:\n" ++
  "  list                                         show every scenario\n" ++
  "  chapters                                     show the chapter hierarchy and references\n" ++
  "  report FILE                                  write a self-contained HTML rulebook\n" ++
  "  report --typst FILE                          write standalone Typst source for printing\n" ++
  "  run [--only TEXT] [--jobs N] DRIVER [ARGS]   run the scenarios against a driver program\n" ++
  "      --step-seconds N       stop waiting for one step after N seconds (60)\n" ++
  "      --scenario-seconds N   stop one scenario after N seconds (600)\n" ++
  "      --run-seconds N        stop the whole run after N seconds (no limit)\n" ++
  "  reach [--models N] [--draws N]               find scenarios for what the written ones do not reach\n" ++
  "      --everything           search as if no scenario had been written\n" ++
  "  reach [--tries N] --with DRIVER [ARGS]       search the SUT for code no scenario has reached\n" ++
  "                                               (the driver's SUT has to carry probes)\n" ++
  "      --places FILE          write every place reached to FILE, one to a line\n" ++
  "  laws                                         hold the rules themselves to the laws\n" ++
  "  laws [--only TEXT] [--step-seconds N] DRIVER [ARGS]\n" ++
  "                                               hold the SUT to the laws alone, without comparing answers\n" ++
  "  vocabulary [FILE]                            write out what a driver needs to know\n" ++
  "  vocabulary --check FILE                      fail if FILE is not what would be written now"

private def driverOptions (laws : Bool) (options : RunOptions) :
    List String → Option (RunOptions × String × List String)
  | [] => none
  | command :: arguments => do
    unless command.startsWith "--" do return (options, command, arguments)
    let value :: rest := arguments | none
    let next ← match command with
      | "--only" => some { options with only := some value }
      | "--step-seconds" => value.toNat?.map fun n => { options with stepSeconds := n }
      | "--jobs" => if laws then none else value.toNat?.map fun n => { options with jobs := n }
      | "--scenario-seconds" => if laws then none else value.toNat?.map fun n => { options with scenarioSeconds := n }
      | "--run-seconds" => if laws then none else value.toNat?.map fun n => { options with runSeconds := some n }
      | _ => none
    driverOptions laws next rest

def parseRun := driverOptions false

inductive ReportFormat where
  | html
  | typst
deriving DecidableEq

def parseReport (args : List String) : Option (ReportFormat × String) := do
  let (format, file) ← match args with
    | [file] => some (ReportFormat.html, file)
    | ["--typst", file] => some (ReportFormat.typst, file)
    | _ => none
  guard (!file.startsWith "--")
  return (format, file)

/-- The command line of a rulebook. -/
def Rulebook.main (book : Rulebook Model Action Returned Announced) (args : List String) :
    IO UInt32 := do
  match args with
  | ["list"] => list book
  | ["chapters"] => showChapters book
  | "report" :: rest =>
    let some (format, file) := parseReport rest | do
      IO.eprintln usage
      return 2
    let result ← match format with
      | .html => do
        let pdf := (System.FilePath.mk file).withExtension "pdf"
        let available ← try
          pure ((← pdf.metadata).type == .file)
        catch _ => pure false
        let companion := if available && pdf.toString != file then pdf.fileName else none
        pure (book.report companion)
      | .typst => pure book.typstReport
    match result with
    | .error problem =>
      IO.eprintln problem
      return 1
    | .ok source =>
      try
        IO.FS.writeFile file source
        return 0
      catch problem =>
        IO.eprintln problem
        return 1
  | ["laws"] => holdRulesToLaws book
  | "laws" :: rest =>
    match driverOptions true {} rest with
    | some (options, command, arguments) =>
      try
        holdToLaws book command arguments.toArray (← randomWord) options.only { step := options.stepSeconds * 1000 }
      catch problem =>
        IO.eprintln problem
        return 2
    | none =>
      IO.eprintln usage
      return 2
  | "reach" :: rest =>
    -- With a driver it is the SUT that is searched, and not the rules.
    let rec searchSut (tries : Nat) (places : Option String) (everything : Bool) :
        List String → Option (Nat × Option String × Bool × String × List String)
      | "--tries" :: count :: more =>
        count.toNat?.bind fun tries => searchSut tries places everything more
      | "--places" :: file :: more => searchSut tries (some file) everything more
      | "--everything" :: more => searchSut tries places true more
      | "--with" :: command :: arguments =>
        if command.startsWith "--" then none else some (tries, places, everything, command, arguments)
      | _ => none
    if let some (tries, places, everything, command, arguments) := searchSut 300 none false rest then
      try
        return ← explore book command arguments.toArray tries (← randomWord) places everything
      catch problem =>
        IO.eprintln problem
        return 2
    let rec options (models draws : Nat) (everything : Bool) : List String → Option (Nat × Nat × Bool)
      | [] => some (models, draws, everything)
      | "--everything" :: more => options models draws true more
      | "--models" :: count :: more =>
        count.toNat?.bind fun models => options models draws everything more
      | "--draws" :: count :: more =>
        count.toNat?.bind fun draws => options models draws everything more
      | _ => none
    match options 5000 40 false rest with
    | some (models, draws, everything) => reach book models draws everything
    | none =>
      IO.eprintln usage
      return 2
  | ["vocabulary"] => writeVocabulary book none
  | ["vocabulary", "--check", file] => checkVocabulary book file
  | ["vocabulary", file] =>
    if file.startsWith "--" then
      IO.eprintln usage
      return 2
    writeVocabulary book (some file)
  | "run" :: rest =>
    match parseRun {} rest with
    | some (options, command, arguments) => run book options command arguments.toArray
    | none =>
      IO.eprintln usage
      return 2
  | _ =>
    IO.eprintln usage
    return 2

end Reglur
