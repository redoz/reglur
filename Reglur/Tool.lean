import Reglur.Runner

/-!
# The command line every rulebook gets

    <rulebook> list
    <rulebook> run [--only TEXT] [--jobs N] DRIVER [DRIVER ARGUMENTS...]
    <rulebook> vocabulary [FILE]
    <rulebook> vocabulary --check FILE

Still to build:

* When a random scenario fails, searching for a shorter one that still fails.
* Reporting what the scenarios cover.
-/

namespace Reglur

open Lean

variable {World Action Returned Announced : Type}
variable [BEq World] [BEq Action] [ToJson Action] [ToJson Returned] [ToJson Announced]

structure RunOptions where
  only : Option String := none
  jobs : Nat := 1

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
def Rulebook.rulesMeetScenarios (book : Rulebook World Action Returned Announced) : IO Bool := do
  for problem in book.problems do
    IO.eprintln s!"{problem}\n"
  return book.problems.isEmpty

def Rulebook.list (book : Rulebook World Action Returned Announced) : IO UInt32 := do
  for script in book.scripts do
    IO.println s!"{script.name} ({script.steps.length} steps)"
  return if ← book.rulesMeetScenarios then 0 else 2

def Rulebook.run (book : Rulebook World Action Returned Announced) (options : RunOptions)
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
  let hands := (dealOut (max 1 options.jobs) scripts).filter (!·.isEmpty)
  let running ← hands.mapM fun hand =>
    IO.asTask (prio := .dedicated) (runAll book command arguments hand)
  let mut results : Results := {}
  for task in running do
    match ← IO.wait task with
    | .ok finished => results := results.merge finished
    | .error problem =>
      IO.eprintln s!"the run was cut short: {problem}"
      return 2
  let seconds := ((← IO.monoMsNow) - began) / 1000
  for failure in results.failures do
    IO.println failure.describe
    IO.println ""
  IO.println (s!"rulebook \"{book.name}\": {scripts.length} scenarios, " ++
    s!"{results.passed} passed, {results.failures.size} failed, " ++
    s!"{results.steps} steps carried out ({seconds}s)")
  return if results.failures.isEmpty then 0 else 1

/-- Write out the rulebook's vocabulary, for the tools that write drivers. -/
def Rulebook.writeVocabulary (book : Rulebook World Action Returned Announced)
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
def Rulebook.checkVocabulary (book : Rulebook World Action Returned Announced)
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
  "  run [--only TEXT] [--jobs N] DRIVER [ARGS]   run the scenarios against a driver program\n" ++
  "  vocabulary [FILE]                            write out what a driver needs to know\n" ++
  "  vocabulary --check FILE                      fail if FILE is not what would be written now"

partial def parseRun (options : RunOptions) : List String → Option (RunOptions × String × List String)
  | "--only" :: text :: rest => parseRun { options with only := some text } rest
  | "--jobs" :: count :: rest =>
    match count.toNat? with
    | some jobs => parseRun { options with jobs := jobs } rest
    | none => none
  | command :: arguments => some (options, command, arguments)
  | [] => none

/-- The command line of a rulebook. -/
def Rulebook.main (book : Rulebook World Action Returned Announced) (args : List String) :
    IO UInt32 := do
  match args with
  | ["list"] => list book
  | ["vocabulary"] => writeVocabulary book none
  | ["vocabulary", "--check", file] => checkVocabulary book file
  | ["vocabulary", file] => writeVocabulary book (some file)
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
