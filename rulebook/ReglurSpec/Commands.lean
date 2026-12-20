import ReglurSpec.Behaviour
import Fixtures.Reservoir
import Fixtures.Tickets

namespace ReglurSpec.Commands

chapter "Using a rulebook" where
  description := "Invoke the rulebook executable with one command. Pass options before the driver executable. Forward everything after that executable unchanged. Numeric arguments are nonnegative decimal integers. A missing command, invalid number, unsupported option or incomplete command prints usage and returns 2. Where a driver or vocabulary output file is expected, a word starting with -- is an option. Use a relative or absolute path for a name starting with --. Failure to launch or greet a driver returns 2."

structure Script where
  name : String
  steps : Nat
deriving DecidableEq

/-- list prints one line per successfully recorded or generated script, then diagnoses any failed expectations on standard error. Exit 2 if any written scenario failed; otherwise exit 0. -/
@[rule "List written scripts in declaration order followed by generated scripts in seed order"]
def listing (scripts : List Script) (lines : List String) : Prop :=
  lines = scripts.map fun s => s!"{s.name} ({s.steps} steps)"

/-- chapters prints the book name, then each chapter's title and qualified name, description and direct references when present. Indent two spaces per level. End the title line with the qualified name in parentheses. Put descriptions and references on separate lines. report FILE writes one offline HTML edition. Return 1 if publication fails. -/
@[rule "Show every chapter exactly once, including nested chapters"]
def contents (names : List String) (shown : List String) : Prop :=
  shown.Perm names ∧ shown.Nodup

@[rule "Identify a chapter by the qualified name at the end of its title line"]
def chapterLine (name line : String) : Prop :=
  line.endsWith s!"({name})" = true

structure OptionValues where
  numeric : Bool
  values : List String

inductive OptionResult where
  | invalid
  | useDefault
  | supplied (text : String)
deriving DecidableEq

/-- Read options from left to right. A value-taking option consumes exactly one argument, even if it starts with --. For example, --only --jobs searches for the literal text --jobs. An empty text argument is a value; a missing argument is an error. Accept leading zeros in decimal counts. Check every occurrence before replacing its previous value. Repeating --everything keeps it enabled.

Stop parsing at the driver name. In driver search, --with introduces that name. Pass the remaining arguments through, even if they look like Reglur options. There is no separate -- terminator. Use only the options listed for the chosen command and mode. -/
@[rule "Use the last supplied value of a repeated option. Reject the command if any value is invalid."]
def optionValue (input : OptionValues) (result : OptionResult) : Prop :=
  let valid := !input.numeric || input.values.all fun s => !s.isEmpty && s.toList.all Char.isDigit
  result = if valid then (input.values.getLast?.map OptionResult.supplied).getD .useDefault
    else .invalid

#guard Id.run do
  let accepts := rules_for% [optionValue]
  let some (options, cmd, args) := Reglur.parseRun {}
    ["--only", "first", "--jobs", "1", "--only", "--jobs", "--jobs", "02", "driver", "--jobs", "-1"]
    | return false
  let some filter := options.only | return false
  return accepts.permits ⟨false, ["first", "--jobs"]⟩ (.supplied filter) &&
    accepts.permits ⟨true, ["1", "02"]⟩ (.supplied "02") &&
    options.jobs == 2 && cmd == "driver" && args == ["--jobs", "-1"] &&
    accepts.permits ⟨true, ["-1", "2"]⟩ .invalid &&
    (Reglur.parseRun {} ["--jobs", "-1", "--jobs", "2", "driver"]).isNone

structure Selection where
  titles : List String
  only : Option String

/-- run [--only TEXT] [--jobs N] [--step-seconds N] [--scenario-seconds N] [--run-seconds N] DRIVER [ARGS]. Check all written expectations before filtering. Refuse an empty selection or failed expectations with status 2. -/
@[rule "For run, select scenario names containing the exact text. For laws with a driver, select law titles instead."]
def selected (input : Selection) (titles : List String) : Prop :=
  titles = input.titles.filter fun title => input.only.all (title.contains ·)

structure Batch where
  jobs : Nat
  scripts : List String

/-- Number scripts before filtering. Use one random six-character prefix of lowercase letters and digits for the entire run. Append a hyphen and the one-based original position padded to at least three digits. Default to one worker. Run nonempty batches concurrently, one driver process per worker. Within a batch, start each script in order with fresh model and handle bindings. Never transfer work to another batch. -/
@[rule "Deal selected scripts round-robin in order. Treat zero jobs as one. Do not start idle workers."]
def distribute (batch : Batch) (workers : List (List String)) : Prop :=
  workers.length = min batch.scripts.length (max 1 batch.jobs) ∧
    workers.flatten.length = batch.scripts.length ∧
    ∀ pair ∈ batch.scripts.zipIdx,
      (workers[pair.2 % max 1 batch.jobs]?.bind (·[pair.2 / max 1 batch.jobs]?)) = some pair.1

@[rule "In Tickets, give the first and fifth scripts to one worker and the third to the other when selecting Walk"]
def walkIns (titles : List String) (workers : List (List Nat)) : Prop :=
  selected ⟨titles,some "Walk"⟩ ["Walk in","Walk in with a companion","Walk in"] ∧
    workers = [[1,5],[3]]

run_meta do
  Lean.addDocStringCore ``walkIns ("Run with --jobs 2 --only Walk. The two examples called Walk in are different scripts. Assign workers by position after selection, but give each script its original run number. Each desk can issue ticket 1 for Jo without sharing a handle or a customer name with the other desk.\n\n```lean\n" ++
    (include_str "../Fixtures/Tickets.lean").trimAscii.toString ++ "\n```")

#guard Id.run do
  let names := Tickets.rulebook.scripts.map (·.name)
  let positions := names.zipIdx.filterMap fun (title,i) =>
    if title.contains "Walk" then some (i+1) else none
  let workers := Reglur.dealOut 2 positions
  letI : Decidable (walkIns names workers) := by unfold walkIns selected; infer_instance
  return decide (walkIns names workers)

structure Admission where
  now : Nat
  runBy : Option Nat

/-- Use one monotonic millisecond deadline across workers. Check it before launching or reusing a driver for each script. At equality the script can still start. With a zero run limit, workers that reach this check in the starting millisecond can each admit their first script. Once admitted, give the greeting a full step limit even if the run expires. Do not recheck admission after greeting. -/
@[rule "The run deadline has passed only when the clock is strictly later"]
def expired (clock : Admission) (past : Bool) : Prop :=
  past = clock.runBy.any (· < clock.now)

@[evidence "A worker at the exact deadline is still on time"]
theorem onTime (now : Nat) : expired ⟨now, some now⟩ false := by
  simp [expired]

structure Worker where
  consecutiveInterruptions : Nat
  pastRunDeadline : Bool

/-- The default step limit is 60 seconds and the scenario limit is 600 seconds. There is no default run limit. Start the scenario clock before start. An interruption discards only this worker's driver. A pass or disagreement resets only this worker's interruption count. The other workers finish their own batches independently. -/
@[rule "Leave the remaining scripts of a worker unstarted after three consecutive interruptions or once the run deadline has passed"]
def skip (worker : Worker) (notRun : Bool) : Prop :=
  notRun = (worker.pastRunDeadline || worker.consecutiveInterruptions ≥ 3)

structure Results where
  failed : Nat
  interrupted : Nat
  unstarted : Nat

/-- Add the counts from all workers. Count each attempted step, including the step that disagreed or was interrupted. Start is not a step. A concurrent group counts once. An invalid greeting or malformed response stops the affected worker. Let other workers finish, then return 2 without a run summary, even if another worker found a disagreement. -/
@[rule "A completed run summary returns 1 for any failure, otherwise 2 for incomplete work, otherwise 0"]
def exitStatus (results : Results) (code : Nat) : Prop :=
  code = if results.failed > 0 then 1
    else if results.interrupted + results.unstarted > 0 then 2 else 0

/-- Print a summary on standard output after all workers finish. Count selected scripts, including interrupted and unstarted scripts. Use the same words for one or many. For example: 2 scenarios, 2 passed, 0 failed, 3 steps carried out. The book name and elapsed time can surround these counts. -/
@[rule "Show the selected and passed counts together, even for one script"]
def runSummary (counts : Nat × Nat) (text : String) : Prop :=
  text.contains s!"{counts.1} scenarios, {counts.2} passed" = true

/-- A script keeps every law only if it completes without a violation. Count it once however many laws were selected. A driver reports what happened. Model-only checks describe what the rules predict. -/
@[rule "Report how many scripts kept every selected law against the driver"]
def lawSummary (kept : Nat) (text : String) : Prop :=
  text.contains s!"{kept} kept every law" = true

/-- Without a driver, return 0 when all scripts keep every law, 1 for a violation, and 2 when no laws were selected. Show at most the first ten counterexamples, but count all scripts in the summary. -/
@[rule "Report how many scripts the rules predict will keep or break a law"]
def modelSummary (counts : Nat × Nat) (text : String) : Prop :=
  text.contains s!"the rules keep every law in {counts.1}, and break one in {counts.2}" = true

/-- laws checks model predictions. laws [--only TEXT] [--step-seconds N] DRIVER [ARGS] checks actual observations for every script. Compare setup with the model, then evaluate selected laws on business steps without requiring agreement with the model. No selected laws gives status 2. Stop after three interrupted scripts in total in driver law mode. -/
@[rule "Report only the first broken law in each script, in step order and then selection order. Skip inapplicable checks."]
def firstBroken (steps : List (List (String × Option Bool))) (broken : Option String) : Prop :=
  broken = (steps.flatten.find? fun check => check.2 == some false).map Prod.fst

inductive LawFinding where
  | continueChecking | broken | interrupted
deriving DecidableEq

/-- In laws_for% the title is the observer display name, a colon and space, then the law title. Match --only against this entire text. Start each script with the initial model's observations. Thereafter use the actual sightings from the immediately preceding report, including setup. A group has one before and one after. An invariant needs only the new view. A transition needs both. Decode each required view with FromJson. A quick step can omit a slow view from the protocol but cannot excuse a law requiring it. -/
@[rule "An unreadable required observation interrupts the script. Only a readable violation breaks a law."]
def finding (answer : Except String (Option Bool)) (result : LawFinding) : Prop :=
  result = match answer with
    | .error _ => .interrupted
    | .ok (some false) => .broken
    | .ok _ => .continueChecking

@[rule "In the reservoir, check capacity first, then water loss, then the amount added"]
def gauge (levels : Option Nat × Option Nat) (results : List LawFinding) : Prop :=
  let capacity := match levels.2 with
    | none => LawFinding.interrupted
    | some n => if n ≤ 20 then .continueChecking else .broken
  results = capacity :: match levels with
    | (some old, some new) =>
      [if new < old then .broken else .continueChecking,
       if new > old + 10 then .broken else .continueChecking]
    | _ => [.interrupted, .interrupted]

run_meta do
  Lean.addDocStringCore ``gauge ("Start with 5 litres. If the gauge reads 12 then 11, both readings are within capacity, but the second pour lost water. Compare 11 with the observed 12, not the predicted 7. A first reading of 25 breaks two laws. Report only capacity unless the reader selected a different set of checks.\n\n```lean\n" ++
    (include_str "../Fixtures/Reservoir.lean").trimAscii.toString ++ "\n```")

private def gaugeChecks (levels : Option Nat × Option Nat) : Bool := Id.run do
  let views := fun (n : Option Nat) => n.toList.map fun litres =>
    (Reservoir.gauge.name, Lean.toJson (Reservoir.Level.mk litres))
  let seen : Reglur.Seen := {
    action := none, returned := .null, announced := .null,
    before := views levels.1, after := views levels.2}
  let results := Reservoir.rulebook.laws.map fun law =>
    let answer := law.check seen
    [LawFinding.continueChecking, .broken, .interrupted].find? fun result =>
      letI : Decidable (finding answer result) := by unfold finding; infer_instance
      decide (finding answer result)
  let some all := results.mapM id | return false
  letI : Decidable (gauge levels all) := by unfold gauge; infer_instance
  return decide (gauge levels all)

#guard Id.run do
  let levels := none :: (List.range 26).map some
  return levels.all fun a => levels.all fun b => gaugeChecks (a,b)

structure LawRun where
  kept : List Nat
  brokenAt : List Nat
  interrupted : Nat

/-- Start written scripts then generated scripts with the same six-character prefix followed by -L and the one-based unpadded position. Use a fresh step budget for start and each step. An invalid reply, failed setup comparison or unreadable law input cuts the script short. Discard its driver, greeting a replacement only if more scripts remain. A broken law ends the script but keeps the driver. Stop after three interruptions in total, even if other scripts completed between them. A broken law takes precedence over interruptions in the exit status. -/
@[rule "Count all steps of completed law checks through the first violation. Count no steps from interrupted scripts."]
def lawSteps (results : LawRun) (count : Nat) : Prop :=
  count = results.kept.sum + results.brokenAt.sum

inductive VocabularyFile where
  | unavailable | invalid | different | current

/-- vocabulary writes pretty JSON and a newline to standard output. vocabulary FILE writes it to a file instead. vocabulary --check FILE parses both JSON values before comparison: whitespace and object key order do not matter, array order does. -/
@[rule "A current vocabulary returns 0. Invalid or stale JSON returns 1. Missing vocabulary or unreadable file returns 2."]
def vocabularyStatus (file : VocabularyFile) (code : Nat) : Prop :=
  code = match file with
    | .current => 0
    | .invalid | .different => 1
    | .unavailable => 2

instance (batch : Batch) (workers : List (List String)) : Decidable (distribute batch workers) := by
  unfold distribute; infer_instance

#guard (List.range 9).all fun jobs => (List.range 17).all fun size =>
  let names := (List.range size).map toString
  decide (distribute ⟨jobs,names⟩ ((Reglur.dealOut (max 1 jobs) names).filter (!·.isEmpty)))

#guard (Reglur.parseRun {} ["--jobs","3","--only","a","driver","--jobs","2"]).any fun (opts,driver,args) =>
  opts.jobs == 3 && opts.only == some "a" && driver == "driver" && args == ["--jobs","2"] &&
  opts.stepSeconds == 60 && opts.scenarioSeconds == 600 && opts.runSeconds.isNone

#guard [["--only"], ["--jobs"], ["--unknown","driver"]].all fun args =>
  (Reglur.parseRun {} args).isNone

end ReglurSpec.Commands
