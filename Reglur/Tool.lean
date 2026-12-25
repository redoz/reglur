import Reglur.Runner
import Reglur.Reach
import Reglur.Explore
import Reglur.Hold
import Reglur.Audit.Publish

/-!
# The command line every rulebook gets

    <rulebook> list
    <rulebook> chapters
    <rulebook> report FILE
    <rulebook> report --typst FILE
    <rulebook> run [CASES] [--only TEXT] [--jobs N] [--step-seconds N] [--scenario-seconds N]
                   [--run-seconds N] DRIVER [DRIVER ARGUMENTS...]
    <rulebook> reach [CASES | --everything] [--models N] [--draws N]
    <rulebook> reach [CASES | --everything] [--tries N] [--places FILE] --with DRIVER [DRIVER ARGUMENTS...]
    <rulebook> laws [CASES] [--law KEY]
    <rulebook> laws [CASES] [--law KEY] [--only TEXT] DRIVER [DRIVER ARGUMENTS...]
    <rulebook> audit DIRECTORY [SELECTION] DRIVER [DRIVER ARGUMENTS...]
    <rulebook> replay FILE [--against-current] [--repeat N] [--reduce] DRIVER [DRIVER ARGUMENTS...]
    <rulebook> vocabulary [FILE]
    <rulebook> vocabulary --check FILE
-/

namespace Reglur

open Lean

variable {Model Action Returned Announced : Type}
variable [BEq Model] [BEq Action] [ToJson Action] [ToJson Returned] [ToJson Announced]

structure RunOptions where
  selection : Selection := {}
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

/--
A few letters and digits picked at random, to set one run of the tool
apart from every other.
-/
def randomWord (length : Nat := 6) : IO String := do
  let letters := "abcdefghijklmnopqrstuvwxyz0123456789".toList
  let mut word := ""
  for _ in [0:length] do
    word := word.push (letters.getD (← IO.rand 0 (letters.length - 1)) 'x')
  return word

private def runNumber (word : String) (position : Nat) : String :=
  let place := toString position
  s!"{word}-{"".pushn '0' (3 - place.length)}{place}"

def numbered {Action : Type} (word : String) (scripts : List (Script Action))
    : List (Script Action × String) :=
  scripts.zipIdx 1 |>.map fun (script, position) => (script, runNumber word position)

/-- Say which scenarios the rules themselves do not meet. True when there are none. -/
def Rulebook.rulesMeetScenarios (book : Rulebook Model Action Returned Announced) : IO Bool := do
  for problem in book.problems do
    IO.eprintln s!"{problem}\n"
  return book.problems.isEmpty

def Rulebook.showChapters (book : Rulebook Model Action Returned Announced) : IO UInt32 := do
  IO.println book.name
  for c in book.chapters do
    let depth :=
      (book.chapters.filter fun parent =>
        parent.name != c.name && parent.name.isPrefixOf c.name).length
    let indent := "".pushn ' ' (2 * (depth + 1))
    IO.println s!"{indent}{c.title} ({c.name})"
    unless c.description.isEmpty do
      IO.println s!"{indent}  {c.description}"
    unless c.references.isEmpty do
      IO.println s!"{indent}  references: {String.intercalate ", " (c.references.map toString)}"
  return 0

def Rulebook.list (book : Rulebook Model Action Returned Announced) : IO UInt32 := do
  for script in book.scripts do
    IO.println s!"{script.name} ({script.steps.length} steps)"
  return if ← book.rulesMeetScenarios then 0 else 2

def Rulebook.run
    (book : Rulebook Model Action Returned Announced) (options : RunOptions) (command : String)
    (arguments : Array String)
    : IO UInt32 := do
  if !(← book.rulesMeetScenarios) then
    IO.eprintln "the rules do not meet the scenarios above, so nothing was run"
    return 2
  let selection := { options.selection with mode := some .compare }
  let plan ← IO.ofExcept (book.plan selection (persistent := false))
  let word ← randomWord
  let scripts :=
    plan.cases.filterMap fun item => do
      guard (options.only.all (item.script.name.contains ·))
      return (item.script, runNumber word item.position)
  if scripts.isEmpty then
    IO.eprintln "no scenarios to run"
    return 2
  let began ← IO.monoMsNow
  let limits : Limits := {
    step := options.stepSeconds * 1000
    scenario := options.scenarioSeconds * 1000
    runBy := options.runSeconds.map fun seconds => began + seconds * 1000
  }
  let hands := (dealOut (max 1 options.jobs) scripts).filter (!·.isEmpty)
  let running ←
    hands.mapM fun hand =>
      IO.asTask (prio := .dedicated) (runAll book command arguments hand limits)
  let mut results : Results := {}
  for task in running do
    match ← IO.wait task with
    | .ok finished => results := results.merge finished
    | .error problem =>
      results := { results with problems := results.problems.push (toString problem) }
  let seconds := ((← IO.monoMsNow) - began) / 1000
  for failure in results.failures do
    IO.println failure.describe
    IO.println ""
  for cut in results.cutShort do
    IO.println cut.describe
    IO.println ""
  for problem in results.problems do
    IO.eprintln s!"the run was cut short: {problem}"
  -- Scenarios that could not be finished are only mentioned when there are some.
  let unfinished :=
    (if results.cutShort.isEmpty then "" else s!"{results.cutShort.size} cut short, ")
      ++ (if results.notRun == 0 then "" else s!"{results.notRun} not run, ")
  IO.println
    (s!"rulebook \"{book.name}\": {scripts.length} scenarios, "
      ++ s!"{results.passed} passed, {results.failures.size} failed, {unfinished}"
      ++ s!"{results.steps} steps carried out ({seconds}s)")
  return results.exitCode

/-- Write out the rulebook's vocabulary, for the tools that write drivers. -/
def Rulebook.writeVocabulary
    (book : Rulebook Model Action Returned Announced) (file : Option String)
    : IO UInt32 := do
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

/--
Check that a vocabulary file says what the rulebook says now. For a build
server: a stale file means the drivers were built from an old vocabulary.
-/
def Rulebook.checkVocabulary (book : Rulebook Model Action Returned Announced) (file : String)
    : IO UInt32 := do
  let some text := book.vocabulary
    | IO.eprintln "this rulebook has no vocabulary: it was not made with `declare_rulebook`"
      return 2
  let written ←
    try
      IO.FS.readFile file
    catch problem =>
      IO.eprintln s!"{file} could not be read: {problem}"
      return 2
  match Json.parse text, Json.parse written with
  | .ok current, .ok onDisk =>
    if sameJson current onDisk then return 0
    IO.eprintln s!"{file} is out of date: write it out again with `vocabulary {file}`, and rebuild \
      the drivers"
    return 1
  | _, _ =>
    IO.eprintln s!"{file} is not a vocabulary file"
    return 1

def usage : String :=
  "usage:\n" ++ "  list                                         show every scenario\n"
    ++ "  chapters                                     show the chapter hierarchy and references\n"
    ++ "  report FILE                                  write a self-contained HTML rulebook\n"
    ++ "  report --typst FILE                          write standalone Typst source for printing\n"
    ++ "  run [CASES] [--only TEXT] [--jobs N] DRIVER [ARGS]\n"
    ++ "      --step-seconds N       stop waiting for one step after N seconds (60)\n"
    ++ "      --scenario-seconds N   stop one scenario after N seconds (600)\n"
    ++ "      --run-seconds N        stop the whole run after N seconds (no limit)\n"
    ++ "  reach [CASES] [--models N] [--draws N]       find scenarios for what the selected ones \
      do \
      not reach\n"
    ++ "      --everything           search as if no scenario had been written\n"
    ++ "  reach [CASES] [--tries N] --with DRIVER [ARGS] search the SUT for code no scenario has \
      reached\n"
    ++ "                                               (the driver's SUT has to carry probes)\n"
    ++ "      --places FILE          write every place reached to FILE, one to a line\n"
    ++ "  laws [CASES] [--law KEY]                    hold the rules themselves to the laws\n"
    ++ "  laws [CASES] [--law KEY] [--only TEXT] [--step-seconds N] DRIVER [ARGS]\n"
    ++ "                                               hold the SUT to the laws alone, without \
      comparing answers\n"
    ++ "  audit DIRECTORY [CASES] [OPTIONS] DRIVER [ARGS] compare and check laws in separate runs\n"
    ++ "      --plan                                   show selection without a driver\n"
    ++ "      --law DECLARATION                        select an exact check independently\n"
    ++ "      --mode compare|laws|both                 select driver passes\n"
    ++ "      --require-specific                       require a check per singleton business step\
      \n"
    ++ "      --require-group                          require a check per simultaneous group\n"
    ++ "      --redact FIELD                           omit a field from exported SUT evidence\n"
    ++ "  replay FILE [--against-current] [--repeat N] [--reduce] DRIVER [ARGS]\n"
    ++ "  CASES for run, laws, audit and reach (without --everything):\n"
    ++ "      --scenario DECLARATION | --seed N        select a written or generated case\n"
    ++ "      --family NAME [--param KEY=VALUE]        select rows from a finite table\n"
    ++ "      --tag TAG | --exclude-tag TAG            include or exclude tagged scenarios\n"
    ++ "  Audit evidence: --require-driver NAME | --require-evidence NAME | --external FILE\n"
    ++ "  Audit and replay identity, before DRIVER:\n"
    ++ "      --implementation-revision REVISION       identify the SUT build\n"
    ++ "      --dependency-digest DIGEST               identify the driver and its dependencies\n"
    ++ "  vocabulary [FILE]                            write out what a driver needs to know\n"
    ++ "  vocabulary --check FILE                      fail if FILE is not what would be written \
      now"

private def Selection.parse (selection : Selection) (flag value : String) (laws : Bool)
    : Option Selection := do
  match flag with
  | "--scenario" => return { selection with scenarios := value :: selection.scenarios }
  | "--seed" => return { selection with seeds := (← value.toNat?) :: selection.seeds }
  | "--family" => return { selection with families := value :: selection.families }
  | "--param" =>
    let key :: value :: more := value.splitOn "="
      | none
    guard (!key.trimAscii.isEmpty)
    return {
      selection with
      parameters := (key, String.intercalate "=" (value :: more)) :: selection.parameters
    }
  | "--tag" => return { selection with tags := value :: selection.tags }
  | "--exclude-tag" => return { selection with exclude := value :: selection.exclude }
  | "--law" => guard laws; return { selection with laws := value :: selection.laws }
  | _ => none

private def Implementation.parse (identity : Implementation) (flag value : String)
    : IO Implementation := do
  let next ←
    match flag with
    | "--implementation-revision" => pure { identity with revision? := some value }
    | "--dependency-digest" => pure { identity with dependencyDigest? := some value }
    | _ => throw (IO.userError s!"unknown option: {flag}")
  IO.ofExcept next.validate
  return next

private def executionOptions (laws requireDriver : Bool) (options : RunOptions)
    : List String → Option (RunOptions × List String)
  | [] => if requireDriver then none else some (options, [])
  | command :: arguments => do
    unless command.startsWith "--" do
      return (options, command :: arguments)
    let value :: rest := arguments
      | none
    let next ←
      match command with
      | "--only" => some { options with only := some value }
      | "--step-seconds" => value.toNat?.map fun n => { options with stepSeconds := n }
      | "--jobs" => if laws then none else value.toNat?.map fun n => { options with jobs := n }
      | "--scenario-seconds" =>
        if laws then none else value.toNat?.map fun n => { options with scenarioSeconds := n }
      | "--run-seconds" =>
        if laws then none else value.toNat?.map fun n => { options with runSeconds := some n }
      | _ =>
        (options.selection.parse command value laws).map fun selection => { options with selection }
    executionOptions laws (requireDriver || command == "--only" || command == "--step-seconds") next
      rest

def parseRun (options : RunOptions) (args : List String)
    : Option (RunOptions × String × List String) := do
  let (options, command :: arguments) ← executionOptions false true options args
    | none
  return (options, command, arguments)

inductive ReportFormat where
  | html
  | typst
deriving DecidableEq

def parseReport (args : List String) : Option (ReportFormat × String) := do
  let (format, file) ←
    match args with
    | [file] => some (ReportFormat.html, file)
    | ["--typst", file] => some (ReportFormat.typst, file)
    | _ => none
  guard (! file.startsWith "--")
  return (format, file)

private def countOption (flag value : String) : IO Nat := do
  let some n := value.toNat?
    | throw (IO.userError s!"expected a number for {flag}")
  return n

private def Rulebook.auditCommand
    (book : Rulebook Model Action Returned Announced) (directory : System.FilePath)
    (args : List String)
    : IO UInt32 := do
  let mut selection : Selection := {}
  let mut implementation : Implementation := {}
  let mut policy : Audit.Policy := {}
  let mut external : Option Audit.External := none
  let mut limits : Limits := {}
  let mut planOnly := false
  let mut rest := args
  while let flag :: tail := rest do
    unless flag.startsWith "--" do
      break
    rest := tail
    if flag == "--plan" then
      planOnly := true
      continue
    if flag == "--require-specific" then
      policy := { policy with requireSpecific := true }
      continue
    if flag == "--require-group" then
      policy := { policy with requireGroup := true }
      continue
    let value :: more := tail
      | throw (IO.userError s!"missing value for {flag}")
    rest := more
    match flag with
    | "--mode" =>
      selection := { selection with mode := some (← IO.ofExcept (fromJson? (.str value))) }
    | "--redact" =>
      policy := { policy with privateFields := value :: policy.privateFields }
    | "--require-driver" =>
      policy := { policy with requireDriver := value :: policy.requireDriver }
    | "--require-evidence" =>
      policy := { policy with requireEvidence := value :: policy.requireEvidence }
    | "--external" =>
      if external.isSome then throw (IO.userError "expected one external results file")
      external := some (← IO.ofExcept (Json.parse (← IO.FS.readFile value) >>= fromJson?))
    | "--step-seconds" =>
      limits := { limits with step := (← countOption flag value) * 1000 }
    | "--scenario-seconds" =>
      limits := { limits with scenario := (← countOption flag value) * 1000 }
    | "--run-seconds" =>
      limits := { limits with runBy := some ((← IO.monoMsNow) + (← countOption flag value) * 1000) }
    | "--implementation-revision" | "--dependency-digest" =>
      implementation ← implementation.parse flag value
    | _ =>
      let some next := selection.parse flag value true
        | throw (IO.userError s!"invalid option or value: {flag}")
      selection := next
  if planOnly then
    if external.isSome || !policy.requireDriver.isEmpty || !policy.requireEvidence.isEmpty then
      throw (IO.userError "evidence options require an audit run")
    unless rest.isEmpty do
      throw (IO.userError "--plan takes no driver")
    IO.println (Audit.describePlan (← IO.ofExcept (book.plan selection))).pretty
    return 0
  let command :: arguments := rest
    | throw (IO.userError "missing audit driver")
  Audit.run book directory command arguments.toArray (← randomWord) {
    selection,
    implementation,
    policy,
    external,
    limits
  }

private def Rulebook.replayCommand
    (book : Rulebook Model Action Returned Announced) (file : String) (args : List String)
    : IO UInt32 := do
  let mut againstCurrent := false
  let mut reduce := false
  let mut implementation : Implementation := {}
  let mut tries := 1
  let mut rest := args
  while let flag :: tail := rest do
    unless flag.startsWith "--" do
      break
    match flag, tail with
    | "--against-current", _ => againstCurrent := true; rest := tail
    | "--reduce", _ => reduce := true; rest := tail
    | "--repeat", n :: more =>
      tries := n.toNat?.getD 0
      if tries == 0 then throw (IO.userError "--repeat needs a positive count")
      rest := more
    | _, value :: more =>
      implementation ← implementation.parse flag value
      rest := more
    | _, _ => throw (IO.userError s!"invalid replay option: {flag}")
  let command :: arguments := rest
    | throw (IO.userError "missing replay driver")
  Replay.run book file command arguments.toArray (← randomWord) againstCurrent tries implementation
    reduce

private def Rulebook.reachCommand
    (book : Rulebook Model Action Returned Announced) (args : List String)
    : IO UInt32 := do
  let mut selection : Selection := {}
  let mut everything := false
  let mut models := none
  let mut draws := none
  let mut tries := none
  let mut places := none
  let mut rest := args
  while let flag :: tail := rest do
    if flag == "--everything" then
      everything := true
      rest := tail
      continue
    let value :: more := tail
      | throw (IO.userError s!"missing value for {flag}")
    rest := more
    match flag with
    | "--with" =>
      if value.startsWith "--" || models.isSome || draws.isSome then throw (IO.userError usage)
      return ← book.explore value more.toArray (tries.getD 300) (← randomWord) places everything
        (selection := selection)
    | "--models" =>
      models := some (← countOption flag value)
    | "--draws" =>
      draws := some (← countOption flag value)
    | "--tries" =>
      tries := some (← countOption flag value)
    | "--places" =>
      places := some value
    | _ =>
      let some next := selection.parse flag value false
        | throw (IO.userError s!"invalid option or value: {flag}")
      selection := next
  if tries.isSome || places.isSome then throw (IO.userError "--tries and --places require --with")
  book.reach (models.getD 5000) (draws.getD 40) everything selection

/-- The command line of a rulebook. -/
def Rulebook.main (book : Rulebook Model Action Returned Announced) (args : List String)
    : IO UInt32 := do
  match args with
  | ["list"] => list book
  | ["chapters"] => showChapters book
  | "audit" :: directory :: rest =>
    try
      if directory == "--plan" then return ← book.auditCommand "." (directory :: rest)
      if directory.startsWith "--" then throw (IO.userError "expected audit directory")
      book.auditCommand directory rest
    catch problem =>
      IO.eprintln problem
      return 2
  | "replay" :: file :: rest =>
    try
      book.replayCommand file rest
    catch problem =>
      IO.eprintln s!"could not run: {problem}"
      return 2
  | "report" :: rest =>
    let some (format, file) := parseReport rest
      | do
        IO.eprintln usage
        return 2
    let result ←
      match format with
      | .html => do
        let pdf := (System.FilePath.mk file).withExtension "pdf"
        let available ←
          try
            pure ((← pdf.metadata).type == .file)
          catch _ =>
            pure false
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
  | "laws" :: rest =>
    try
      match executionOptions true false {} rest with
      | some (options, []) => book.holdRulesToLaws options.selection
      | some (options, command :: arguments) =>
        holdToLaws book command arguments.toArray (← randomWord) options.only
          { step := options.stepSeconds * 1000 } (selection := options.selection)
      | none => throw (IO.userError usage)
    catch problem =>
      IO.eprintln problem
      return 2
  | "reach" :: rest =>
    try
      book.reachCommand rest
    catch problem =>
      IO.eprintln problem
      return 2
  | ["vocabulary"] =>
    writeVocabulary book none
  | ["vocabulary", "--check", file] =>
    checkVocabulary book file
  | ["vocabulary", file] =>
    if file.startsWith "--" then
      IO.eprintln usage
      return 2
    writeVocabulary book (some file)
  | "run" :: rest =>
    match parseRun {} rest with
    | some (options, command, arguments) =>
      try
        run book options command arguments.toArray
      catch problem =>
        IO.eprintln problem
        return 2
    | none =>
      IO.eprintln usage
      return 2
  | _ =>
    IO.eprintln usage
    return 2

end Reglur
