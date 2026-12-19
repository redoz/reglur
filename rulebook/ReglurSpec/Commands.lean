import ReglurSpec.Behaviour

namespace ReglurSpec.Commands

chapter "Using a rulebook" where
  description := "Invoke the rulebook executable with one command. Pass options before the driver executable. Forward everything after that executable unchanged. Numeric arguments are nonnegative decimal integers. A missing command, invalid number or incomplete command prints usage and returns 2."

structure Script where
  name : String
  steps : Nat
deriving DecidableEq

/-- list prints one line per successfully recorded or generated script, then diagnoses any failed expectations on standard error. Exit 2 if any written scenario failed; otherwise exit 0. -/
@[rule "List written scripts in declaration order followed by generated scripts in seed order"]
def listing (scripts : List Script) (lines : List String) : Prop :=
  lines = scripts.map fun s => s!"{s.name} ({s.steps} steps)"

/-- chapters prints the book name, then each chapter's title and qualified name, description and direct references when present. Indent two spaces per level. report FILE writes one offline HTML edition. Return 1 if publication fails. -/
@[rule "Show every chapter exactly once, including nested chapters"]
def contents (names : List String) (shown : List String) : Prop :=
  shown.Perm names ∧ shown.Nodup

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

/-- Number scripts before filtering. Prefix the one-based number (at least three digits) with six random lowercase letters or digits and a hyphen. Default to one worker. Each nonempty worker runs sequentially with its own driver. -/
@[rule "Deal selected scripts round-robin in order. Treat zero jobs as one. Do not start idle workers."]
def distribute (batch : Batch) (workers : List (List String)) : Prop :=
  workers.length = min batch.scripts.length (max 1 batch.jobs) ∧
    workers.flatten.length = batch.scripts.length ∧
    ∀ pair ∈ batch.scripts.zipIdx,
      (workers[pair.2 % max 1 batch.jobs]?.bind (·[pair.2 / max 1 batch.jobs]?)) = some pair.1

structure Worker where
  consecutiveInterruptions : Nat
  pastRunDeadline : Bool

/-- The default step limit is 60 seconds and the scenario limit is 600 seconds. There is no default run limit. Start the scenario clock before start. Allow 1500 ms beyond the advertised budget for the driver to finish stopping. A pass or disagreement resets the interruption count. -/
@[rule "Leave the remaining scripts of a worker unstarted after three consecutive interruptions or once the run deadline has passed"]
def skip (worker : Worker) (notRun : Bool) : Prop :=
  notRun = (worker.pastRunDeadline || worker.consecutiveInterruptions ≥ 3)

structure Results where
  failed : Nat
  interrupted : Nat
  unstarted : Nat

/-- Count each attempted step, including the step that disagreed or was interrupted. Start is not a step. An invalid greeting or malformed response prevents a run verdict and returns 2. -/
@[rule "A completed run summary returns 1 for any failure, otherwise 2 for incomplete work, otherwise 0"]
def exitStatus (results : Results) (code : Nat) : Prop :=
  code = if results.failed > 0 then 1
    else if results.interrupted + results.unstarted > 0 then 2 else 0

/-- laws checks model predictions. laws [--only TEXT] [--step-seconds N] DRIVER [ARGS] checks actual observations for every script. Compare setup with the model, then evaluate selected laws on business steps without requiring agreement with the model. No selected laws gives status 2. Stop after three interrupted scripts in total in driver law mode. -/
@[rule "Report only the first broken law in each script, in step order and then selection order. Skip inapplicable checks."]
def firstBroken (steps : List (List (String × Option Bool))) (broken : Option String) : Prop :=
  broken = (steps.flatten.find? fun check => check.2 == some false).map Prod.fst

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

end ReglurSpec.Commands
