import ReglurSpec.Behaviour
import ReglurSpec.Execution
import Courses

namespace ReglurSpec.Commands

chapter "Using a rulebook" where
  description := "Put options before the driver executable. Reglur forwards later arguments unchanged. Use nonnegative decimal integers for numeric options. Use a relative or absolute path for a file name that starts with --.\n\nStatus 0 means success. Status 1 reports a failure. Status 2 means Reglur could not finish the check. A failure takes precedence over an interruption. For missing commands, invalid numbers and unsupported options, Reglur prints usage and returns 2."

structure Script where
  name : String
  steps : Nat
deriving DecidableEq

/--
list prints one line for each successfully recorded or generated script. It then reports failed expectations on standard error. If any written scenario failed, list returns 2. Otherwise, it returns 0.
-/
@[rule "The list command must show written scripts in declaration order, then generated scripts in seed order."]
def listing (scripts : List Script) (lines : List String) : Prop :=
  lines = scripts.map fun s => s!"{s.name} ({s.steps} steps)"

/--
chapters prints the book name, then each chapter's title and qualified name. Where available, it also prints the description and direct references. Indent two spaces per level. Enclose the qualified name in parentheses. Put descriptions and references on separate lines.

report FILE writes one offline HTML edition. If publication fails, the command returns 1.
-/
@[rule "The chapters command must show every chapter exactly once, including nested chapters."]
def contents (names : List String) (shown : List String) : Prop := shown.Perm names ∧ shown.Nodup

@[rule "Each chapter title line must end with the chapter's qualified name in parentheses."]
def chapterLine (name line : String) : Prop := line.endsWith s!"({name})" = true

@[rule "For report FILE, the command must select HTML. For report --typst FILE, it must select Typst."]
def reportFormat (args : List String) (selection : Option (Reglur.ReportFormat × String)) : Prop :=
  selection
    = match args with
      | [file] => if file.startsWith "--" then none else some (.html, file)
      | ["--typst", file] => if file.startsWith "--" then none else some (.typst, file)
      | _ => none

@[rule "When the filename is missing or starts with two hyphens, the report command must reject the arguments."]
def reportPath (args : List String) (selection : Option (Reglur.ReportFormat × String)) : Prop :=
  (args.getLast?.all (·.startsWith "--") = true) → selection = none

#guard Id.run do
  let accepts := rules_for% [reportFormat, reportPath]
  return [
    [], ["book.typ"], ["--typst"], ["--typst", "book.typ"], ["--other", "book"],
    ["--typst", "--bad"], ["--typst", "book", "extra"]
  ].all fun args => accepts.permits args (Reglur.parseReport args)

structure OptionValues where
  numeric : Bool
  values : List String

inductive OptionResult where
  | invalid
  | useDefault
  | supplied (text : String)
deriving DecidableEq

/--
Read options from left to right. An option that takes a value consumes exactly one argument. This applies even if the argument starts with --. For example, --only --jobs searches for the literal text --jobs. An empty text argument is a value. A missing argument is an error. Accept leading zeros in decimal counts. Before replacing a previous value, check the new value. Repeating --everything keeps it enabled.

At the driver name, stop parsing options. In driver search, --with introduces that name. Even if the remaining arguments look like Reglur options, pass them to the driver. There is no separate -- terminator. Use only the options listed for the chosen command and mode.
-/
@[rule "If any value is invalid, Reglur must reject the command. Otherwise, Reglur must use the last supplied value of each single-valued option."]
def optionValue (input : OptionValues) (result : OptionResult) : Prop :=
  let valid := !input.numeric || input.values.all fun s => !s.isEmpty && s.toList.all Char.isDigit
  result
    = if valid then
        (input.values.getLast?.map OptionResult.supplied).getD .useDefault
      else
        .invalid

#guard Id.run do
  let accepts := rules_for% [optionValue]
  let some (options, cmd, args) :=
      Reglur.parseRun {} [
        "--only", "first", "--jobs", "1", "--only", "--jobs", "--jobs", "02", "driver", "--jobs",
        "-1"
      ]
    | return false
  let some filter := options.only
    | return false
  return accepts.permits ⟨false, ["first", "--jobs"]⟩ (.supplied filter)
    && accepts.permits ⟨true, ["1", "02"]⟩ (.supplied "02") && options.jobs == 2 && cmd == "driver"
    && args == ["--jobs", "-1"] && accepts.permits ⟨true, ["-1", "2"]⟩ .invalid
    && (Reglur.parseRun {} ["--jobs", "-1", "--jobs", "2", "driver"]).isNone

structure Selection where
  titles : List String
  only : Option String

/--
run [--only TEXT] [--jobs N] [--step-seconds N] [--scenario-seconds N] [--run-seconds N] DRIVER [ARGS]. Before filtering, check all written expectations. If any expectation fails or the selection is empty, return 2.
-/
@[rule "For run, --only must select scenario names that contain the exact text. For laws with a driver, --only must apply the same test to law titles."]
def selected (input : Selection) (titles : List String) : Prop :=
  titles = input.titles.filter fun title => input.only.all (title.contains ·)

structure Batch where
  jobs : Nat
  scripts : List String

/--
Before filtering, number scripts from one. For the entire run, use one random six-character prefix of lowercase letters and digits. Pad each original position to at least three digits. Append a hyphen and the padded position to the prefix.

The default is one worker. Run nonempty batches concurrently. Use one driver process per worker. Within a batch, start scripts in order. For each script, use a fresh model and fresh handle bindings. Never transfer work to another batch.
-/
@[rule "Reglur must distribute selected scripts in order by round-robin assignment. It must treat zero jobs as one. It must not start idle workers."]
def distribute (batch : Batch) (workers : List (List String)) : Prop :=
  workers.length = min batch.scripts.length (max 1 batch.jobs)
    ∧ workers.flatten.length = batch.scripts.length
    ∧ ∀ pair ∈ batch.scripts.zipIdx,
      (workers[pair.2 % max 1 batch.jobs]?.bind (·[pair.2 / max 1 batch.jobs]?)) = some pair.1

/--
Run the course example with `--jobs 2 --only Invite`. Assign workers by
position in the selection. Keep the original run numbers. Each order can
issue invitation 1 for Jo. Workers share neither a code nor a learner name.
-/
@[rule "For the three invitation scenarios, the first of two workers must receive scripts 4 and 8. The second must receive script 6."]
def walkIns (titles : List String) (workers : List (List Nat)) : Prop :=
  selected ⟨titles, some "Invite"⟩ [
      "Invite a learner after payment", "Invite two learners for the last seat",
      "Invite the same learner again"
    ]
    ∧ workers = [[4, 8], [6]]

#guard (rules_for% [selected]).permits ⟨["Invite", "Pay", "Invite"], some "Invite"⟩
  ["Invite", "Invite"]

/--
`audit --plan` lists the selected scripts and checks without starting the system under test.
Use the same case selectors for `run`, `laws`, `audit` and the baseline of `reach`.
Choose a qualified declaration with `--scenario` or a zero-based seed with `--seed`.
Do not mix declarations and seeds. Select checks independently with `--law` in `laws`
and in audits that check laws. Use `--tag` to include cases and `--exclude-tag`
to omit them. Repeat a selector to include alternatives. Reject unknown selectors and
empty explicit selections before starting a driver. In `run` and driver `laws`, apply
`--only` within the selection.
-/
@[rule "Only scenarios with the requested tag and without the excluded tag qualify."]
def tagged (input : List String × Option String × Option String) (qualifies : Bool) : Prop :=
  qualifies = (input.2.1.all input.1.contains && ! input.2.2.any input.1.contains)

#guard (rules_for% [tagged]).permits (["review"], some "review", none) true
#guard (rules_for% [tagged]).permits (["reviewed"], some "review", none) false

structure Candidate where
  position : Nat
  declaration : Option String
  seed : Option Nat
  tags : List String

structure CaseSelection where
  cases : List Candidate
  declarations : List String := []
  seeds : List Nat := []
  includeTags : List String := []
  excludeTags : List String := []

@[rule "Each command must keep matching cases in book order with their original positions. Exclusions take precedence."]
def casePositions (selection : CaseSelection) (positions : List Nat) : Prop :=
  positions
    = selection.cases.filterMap fun c => do
      guard (selection.declarations.isEmpty || c.declaration.any selection.declarations.contains)
      guard (selection.seeds.isEmpty || c.seed.any selection.seeds.contains)
      guard (selection.includeTags.isEmpty || selection.includeTags.any c.tags.contains)
      guard (! selection.excludeTags.any c.tags.contains)
      return c.position

private def candidates : List Candidate := [
  ⟨1, some "Admission.race", none, ["race"]⟩, ⟨2, some "Admission.single", none, []⟩,
  ⟨3, none, some 0, []⟩, ⟨4, none, some 1, []⟩
]

#guard (rules_for% [casePositions]).permits { cases := candidates, excludeTags := ["race"] }
  [2, 3, 4]
#guard (rules_for% [casePositions]).permits { cases := candidates, seeds := [1, 0, 1] } [3, 4]
#guard (rules_for% [casePositions]).permits
  { cases := candidates, includeTags := ["race"], excludeTags := ["race"] } []

/--
`audit DIRECTORY DRIVER` publishes the rulebook, audit and JSON evidence in DIRECTORY.
Without laws it performs comparison alone. `--mode compare` and `--mode laws` request
one pass. `--require-specific` requires an action check for each individual business
step. `--redact FIELD` withholds that field from public observations. Keep the original
scripts and observations in `.reglur/runs/` private.

`replay FILE DRIVER` uses the recorded mode and checks. Use `--repeat N` to run a case
several times. Reject incompatible or changed recordings. Require `--against-current`
for a different edition with the same vocabulary.
-/
@[rule "By default, the audit must compare predictions and then check selected laws in a fresh run."]
def auditPasses (hasLaws : Bool) (passes : List String) : Prop :=
  passes = if hasLaws then ["compare", "laws"] else ["compare"]

#guard (rules_for% [auditPasses]).permits true ["compare", "laws"]

#guard Id.run do
  let names := Courses.rulebook.scripts.map (·.name)
  let positions :=
    names.zipIdx.filterMap fun (title, i) => if title.contains "Invite" then some (i + 1) else none
  let workers := Reglur.dealOut 2 positions
  letI : Decidable (walkIns names workers) := by unfold walkIns selected; infer_instance
  return decide (walkIns names workers)

structure Admission where
  now : Nat
  runBy : Option Nat

/--
All workers use one deadline measured in milliseconds on a monotonic clock. For each script, check the deadline before launching or reusing a driver. At the exact deadline, the script can still start. With a zero run limit, each worker can admit its first script if it checks in the starting millisecond.

After admission, the greeting gets the full step limit even if the run deadline passes. After the greeting, do not repeat the admission check.
-/
@[rule "Only a clock reading strictly later than the run deadline counts as late."]
def expired (clock : Admission) (past : Bool) : Prop := past = clock.runBy.any (· < clock.now)

@[evidence "At the exact deadline, a worker is still on time."]
theorem onTime (now : Nat) : expired ⟨now, some now⟩ false := by simp [expired]

structure Worker where
  consecutiveInterruptions : Nat
  pastRunDeadline : Bool

/--
The default step limit is 60 seconds. The default scenario limit is 600 seconds. There is no default run limit. Start the scenario clock before sending the start request.

After an interruption, only the affected worker discards its driver. A pass or disagreement resets only that worker's interruption count. The other workers finish their batches independently.
-/
@[rule "After three consecutive interruptions or after the run deadline passes, a worker must not start another script."]
def skip (worker : Worker) (notRun : Bool) : Prop :=
  notRun = (worker.pastRunDeadline || worker.consecutiveInterruptions ≥ 3)

@[evidence "After the deadline or three consecutive interruptions, the worker skips the script. Its verdict is Not run."]
theorem scriptSkipped
    (worker : Worker)
    (number : Nat) (scenario : String) (planned : Nat)
    (stop : worker.pastRunDeadline = true ∨ worker.consecutiveInterruptions ≥ 3)
    : skip worker true ∧ Execution.progress.Allows .waiting .notRun
      ∧ Execution.verdict ⟨planned, 0, .neverStarted⟩ .notRun
      ∧ Execution.unstarted ⟨number, scenario, .notRun, planned, 0⟩ := by
  refine ⟨?_, by decide, rfl, fun _ => rfl⟩
  rcases stop with late | interrupted
  · simp [skip, late]
  · simp [skip, interrupted]

structure Results where
  failed : Nat
  interrupted : Nat
  unstarted : Nat

/--
Add the counts from all workers. Count each attempted step, including a step that ended in disagreement or interruption. Start is not a step. A concurrent group counts once.

An invalid greeting or malformed response stops the affected worker. Preserve every
earlier verdict, including those from that worker. Let the others finish.
Count a missing announcement comparison as incomplete. A disagreement takes
precedence over an incomplete comparison or a driver error, including at shutdown.
-/
@[rule "Any failure must give status 1. Otherwise, incomplete work must give status 2. A complete run without failures must give status 0."]
def exitStatus (results : Results) (code : Nat) : Prop :=
  code
    = if results.failed > 0 then
        1
      else if results.interrupted + results.unstarted > 0 then
        2
      else
        0

#guard (rules_for% [exitStatus]).permits ⟨1, 1, 2⟩ 1
#guard (rules_for% [exitStatus]).permits ⟨0, 1, 0⟩ 2
#guard (rules_for% [exitStatus]).permits ⟨0, 0, 0⟩ 0

@[evidence "The runner assigns the required status to every combination of worker results."]
theorem runnerStatus (results : Reglur.Results)
    : exitStatus
      ⟨
        results.failures.size + results.broken.size,
        results.cutShort.size + results.problems.size,
        results.notRun
      ⟩
      results.exitCode.toNat := by
  unfold exitStatus Reglur.Results.exitCode
  split <;> first | rfl | (split <;> rfl)

/--
After all workers finish, print a summary on standard output. Count selected scripts, including interrupted and unstarted scripts. Use the same words for one or many. For example: 2 scenarios, 2 passed, 0 failed, 3 steps carried out. The book name and elapsed time can surround these counts.
-/
@[rule "Even for one script, the run summary must show the selected and passed counts together."]
def runSummary (counts : Nat × Nat) (text : String) : Prop :=
  text.contains s!"{counts.1} scenarios, {counts.2} passed" = true

/-- Count each completed script once. Report scripts with no applicable law separately. -/
@[rule "For checks with a driver, the summary must show how many scripts kept every applicable law."]
def lawSummary (kept : Nat) (text : String) : Prop :=
  text.contains s!"{kept} kept every applicable law" = true

/-- Show at most the first ten counterexamples. Count all scripts in the summary. -/
@[rule "The model summary must show how many scripts keep every applicable law and how many break at least one."]
def modelSummary (counts : Nat × Nat) (text : String) : Prop :=
  text.contains s!"the rules keep every applicable law in {counts.1}, and break one in {counts.2}"
    = true

structure LawCoverage where
  applications : List Nat
  broken : Nat := 0
  interruptions : Nat := 0

/--
In both law modes, identify each selection by position, even for equal
titles. Report every unused selection by name. A violation takes precedence.
-/
@[rule "If any selected law never applies and no law breaks, the laws command must return 2."]
def lawStatus (coverage : LawCoverage) (code : Nat) : Prop :=
  code
    = if coverage.broken > 0 then
        1
      else if (coverage.applications = [] ∨ 0 ∈ coverage.applications)
          ∨ coverage.interruptions > 0 then
        2
      else
        0

#guard (rules_for% [lawStatus]).permits { applications := [2, 0] } 2
#guard (rules_for% [lawStatus]).permits { applications := [], interruptions := 1 } 2
#guard (rules_for% [lawStatus]).permits { applications := [1, 2] } 0
#guard (rules_for% [lawStatus]).permits { applications := [1, 0], broken := 1 } 1

@[evidence "Given the application counts, both law commands assign the required status."]
theorem checkedStatus (coverage : LawCoverage)
    : lawStatus coverage
      (Reglur.lawExitCode coverage.applications.length (coverage.applications.countP (· != 0))
        coverage.broken coverage.interruptions).toNat := by
  have unused
      : coverage.applications.countP (· != 0) < coverage.applications.length
        ↔ 0 ∈ coverage.applications := by
    rw [Nat.lt_iff_le_and_ne]
    simp [List.countP_le_length, ne_eq]
  unfold lawStatus Reglur.lawExitCode
  simp only [Bool.or_eq_true, beq_iff_eq, List.length_eq_zero_iff, decide_eq_true_eq, unused]
  split <;> first | rfl | (split <;> rfl)

/--
With no driver, laws checks the selected laws against model predictions for the selected scripts. With a driver, laws [--only TEXT] [--step-seconds N] DRIVER [ARGS] checks actual observations for those scripts. Compare setup with the model. Then evaluate the selected laws on business steps. These steps need not agree with the model.

If no laws are selected, return 2. In driver law mode, stop after three interrupted scripts in total.
-/
@[rule "Reglur must skip inapplicable checks. For each script, it must report only the first violation in step order, then selection order."]
def firstBroken (steps : List (List (String × Option Bool))) (broken : Option String) : Prop :=
  broken = (steps.flatten.find? fun check => check.2 == some false).map Prod.fst

inductive LawFinding where
  | continueChecking
  | broken
  | interrupted
deriving DecidableEq

/--
In laws_for%, the title consists of the observer display name, a colon and space, then the law title. Match --only against this entire text.

Start each script with the initial model's observations. Thereafter, use the actual observations from the immediately preceding report, including setup. A group has one set of observations before execution and one after. An invariant needs only the new view. A transition needs both views. Decode each required view with FromJson. The protocol permits a quick step to omit a slow view. A law that requires that view still needs it.
-/
@[rule "If a required observation is unreadable, Reglur must interrupt the script. Only a readable violation can break a law."]
def finding (answer : Except String (Option Bool)) (result : LawFinding) : Prop :=
  result
    = match answer with
      | .error _ => .interrupted
      | .ok (some false) => .broken
      | .ok _ => .continueChecking

/--
Start with five seats. If the summary shows 12 then 11, both totals are
within capacity. The second loses a seat. Compare 11 with the observed 12,
even if the expected total was seven. A first reading of 25 breaks two laws.
Report the capacity violation first.
-/
@[rule "For a course order, Reglur must check capacity first, then a decrease, then the number of seats added."]
def gauge (levels : Option Nat × Option Nat) (results : List LawFinding) : Prop :=
  let capacity :=
    match levels.2 with
    | none => LawFinding.interrupted
    | some n => if n ≤ 20 then .continueChecking else .broken
  results
    = capacity :: match levels with
      | (some old, some new) => [
        if new < old then .broken else .continueChecking,
        if new > old + 10 then .broken else .continueChecking
      ]
      | _ => [.interrupted, .interrupted]

private def gaugeChecks (levels : Option Nat × Option Nat) : Bool := Id.run do
  let views := fun (n : Option Nat) =>
    n.toList.map fun total => (Courses.summary.name, Lean.toJson (Courses.Summary.mk total false))
  let seen : Reglur.Seen := {
    action := some (Lean.toJson (Courses.Action.add 2))
    returned := .null
    announced := .null
    before := views levels.1
    after := views levels.2
  }
  let results :=
    (Courses.rulebook.laws.take 3).map fun law =>
      let answer := law.check seen
      [LawFinding.continueChecking, .broken, .interrupted].find? fun result =>
        letI : Decidable (finding answer result) := by unfold finding; infer_instance
        decide (finding answer result)
  let some all := results.mapM id
    | return false
  letI : Decidable (gauge levels all) := by unfold gauge; infer_instance
  return decide (gauge levels all)

#guard Id.run do
  let levels := none :: (List.range 26).map some
  return levels.all fun a => levels.all fun b => gaugeChecks (a, b)

structure LawRun where
  kept : List Nat
  brokenAt : List Nat
  interrupted : Nat

/--
Run written scripts before generated scripts. Use the same six-character prefix for all scripts. Append -L and the one-based position without padding. Use a fresh step budget for start and for each step.

An invalid reply, a failed setup comparison or an unreadable law input interrupts the script. After an interruption, discard the driver. Only if more scripts remain, greet a replacement. A broken law ends the script, but Reglur keeps the driver.

After three interruptions in total, stop checking even if other scripts completed between interruptions. For the exit status, a broken law takes precedence over interruptions.
-/
@[rule "For completed law checks, Reglur must count all steps up to and including the first violation. It must not count steps from interrupted scripts."]
def lawSteps (results : LawRun) (count : Nat) : Prop :=
  count = results.kept.sum + results.brokenAt.sum

inductive VocabularyFile where
  | unavailable
  | invalid
  | different
  | current

/--
vocabulary writes formatted JSON and a newline to standard output. vocabulary FILE writes the same output to a file. Before comparison, vocabulary --check FILE parses both JSON values. Whitespace and object key order do not affect the comparison. Array order matters.
-/
@[rule "For a current vocabulary, the check must return 0. For invalid or stale JSON, it must return 1. For a missing vocabulary or an unreadable file, it must return 2."]
def vocabularyStatus (file : VocabularyFile) (code : Nat) : Prop :=
  code
    = match file with
      | .current => 0
      | .invalid | .different => 1
      | .unavailable => 2

instance (batch : Batch) (workers : List (List String)) : Decidable (distribute batch workers) := by
  unfold distribute; infer_instance

#guard (List.range 9).all fun jobs =>
  (List.range 17).all fun size =>
    let names := (List.range size).map toString
    decide (distribute ⟨jobs, names⟩ ((Reglur.dealOut (max 1 jobs) names).filter (!·.isEmpty)))

#guard (Reglur.parseRun {} ["--jobs", "3", "--only", "a", "driver", "--jobs", "2"]).any
  fun (opts, driver, args) =>
    opts.jobs == 3 && opts.only == some "a" && driver == "driver" && args == ["--jobs", "2"]
      && opts.stepSeconds == 60 && opts.scenarioSeconds == 600 && opts.runSeconds.isNone

#guard [["--only"], ["--jobs"], ["--unknown", "driver"]].all fun args =>
  (Reglur.parseRun {} args).isNone

end ReglurSpec.Commands
