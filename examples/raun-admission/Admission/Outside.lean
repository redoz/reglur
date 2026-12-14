import Reglur
import Admission.Rules

/-!
# The laws of admission, as seen from outside

Each law is a statement about one step as anyone watching the run loop can
see it: what was done, what the loop announced, and what could be seen of it
before and after. They use the same words as the rules: who may run together,
and who the line lets in.

They are held against Raun's own loop directly, with no model deciding the
answers, and against the rules, to see that the rules keep them too.

How to read this file, top to bottom:

1. What is seen
2. Running together
3. Who is let in
4. How a run ends
-/

namespace Admission

open Lean

/-! ## 1. What is seen -/

deriving instance FromJson for Resource, Mode, Use, Candidate, Loop, Returned, Why, Notice, Action

/-- One step, as seen from outside. -/
structure Step where
  action    : Action
  returned  : Returned
  announced : List Notice
  before    : Loop
  after     : Loop

def readLoop (views : List (String × Json)) : Except String Loop :=
  match views.lookup "the run loop" with
  | some view => fromJson? view
  | none => .error "nothing seen of the run loop"

/-- A law about what can be seen after any step. -/
def stateLaw (title : String) (holds : Loop → Bool) : Reglur.Law :=
  (title, fun seen => do return some (holds (← readLoop seen.after)))

/-- A law about one step. -/
def stepLaw (title : String) (holds : Step → Bool) : Reglur.Law :=
  (title, fun seen => do
    let some action := seen.action | return none
    let announced ← if seen.announced.isNull then pure [] else fromJson? seen.announced
    return some (holds
      { action := ← fromJson? action, returned := ← fromJson? seen.returned, announced := announced,
        before := ← readLoop seen.before, after := ← readLoop seen.after }))

namespace Step

/-- The line when the step was taken. For the step
that begins the run, those are the ones it was given. -/
def waitingBefore (step : Step) : List Candidate :=
  match step.action with
  | .run _ candidates => if step.returned == .done then candidates else step.before.inLine
  | _ => step.before.inLine

/-- The names the loop said started, in the order it said so. -/
def startedNow (step : Step) : List String :=
  step.announced.filterMap fun notice =>
    match notice with
    | .started name => some name
    | _ => none

def finishedNow (step : Step) : List String :=
  step.announced.filterMap fun notice =>
    match notice with
    | .finished name => some name
    | _ => none

/-- The names the loop said never ran, in the order it said so. -/
def notRunNow (step : Step) : List String :=
  step.announced.filterMap fun notice =>
    match notice with
    | .notRun name _ => some name
    | _ => none

/-- Who stopped running in this step. -/
def leftNow (step : Step) : List String :=
  match step.action, step.returned with
  | .finish name, .done => [name]
  | .fault name, .done => [name]
  | .endsCancelled name, .done => [name]
  | _, _ => []

/-- Whether the run ended in this step. -/
def endsNow (step : Step) : Bool := !step.before.ended && step.after.ended

/-- Those still running once the one that left has left. -/
def stillRunning (step : Step) : List Candidate :=
  step.before.running.filter (!step.leftNow.contains ·.name)

/-- How many may be running once the line has been gone down in this step. A
stopped run lets no one in. Nor does a cancelled one, except that a run lets
one candidate in before it heeds a cancellation. -/
def room (step : Step) : Nat :=
  if step.before.stopRequested then 0
  else if step.before.cancelRequested then (if step.before.startedSoFar == 0 then min step.after.limit 1 else 0)
  else step.after.limit

end Step

/-- Whether a run lets anyone in at all, as far as stopping and cancelling
go. -/
def Loop.letsIn (loop : Loop) : Bool :=
  !loop.stopRequested && !(loop.cancelRequested && loop.startedSoFar > 0)

def outsideLaws : List Reglur.Law := [

  -- 2. Running together

  stateLaw "those running may run together" fun loop =>
    mayRunTogether loop.running,

  stateLaw "no more candidates run at once than the limit" fun loop =>
    loop.running.length ≤ loop.limit,

  -- 3. Who is let in

  -- This is the rule itself: the line is gone down from the front, and each
  -- candidate that fits beside those already in is let in.
  stepLaw "those let in are those the line gives, gone down from the front" fun step =>
    step.startedNow == (letIn step.room step.stillRunning step.waitingBefore).map (·.name),

  -- And this is what the rule is for. It holds of a run that has ended too:
  -- a run may not end with someone left who could have run.
  stateLaw "while there is room, no candidate waits that would fit" fun loop =>
    !loop.letsIn || loop.running.length ≥ loop.limit
      || loop.inLine.all fun candidate => !mayRunTogether (loop.running ++ [candidate]),

  stepLaw "those running are those that were, less the one that left, and then those let in" fun step =>
    step.after.running.map (·.name) == step.stillRunning.map (·.name) ++ step.startedNow,

  stepLaw "those in line are those that were, less those let in" fun step =>
    step.after.inLine == step.waitingBefore.filter (!step.startedNow.contains ·.name)
      && step.after.startedSoFar == step.before.startedSoFar + step.startedNow.length,

  stepLaw "only what was running finishes, and only when it is told to" fun step =>
    step.finishedNow == (match step.action, step.returned with
      | .finish name, .done => [name]
      | _, _ => []),

  stepLaw "once a stop is asked for, no one is let in" fun step =>
    !step.before.stopRequested || step.startedNow.isEmpty,

  stepLaw "once a run is cancelled, no one is let in, except one if no one has been yet" fun step =>
    !step.before.cancelRequested
      || step.startedNow.length ≤ (if step.before.startedSoFar == 0 then 1 else 0),

  -- 4. How a run ends

  stepLaw "the run is said to finish exactly when it ends, and last of all" fun step =>
    let saidFinished := step.announced.any fun notice =>
      match notice with
      | .runFinished _ => true
      | _ => false
    saidFinished == step.endsNow
      && (!saidFinished || (match step.announced.getLast? with
            | some (.runFinished _) => true
            | _ => false)),

  stateLaw "a run that has begun is over exactly when no one is running" fun loop =>
    loop.limit == 0 || loop.ended == loop.running.isEmpty,

  -- Nobody is dropped.
  stepLaw "when the run ends, every candidate still in line is said not to have run, in line" fun step =>
    step.notRunNow == (if step.endsNow then step.after.inLine.map (·.name) else []),

  stepLaw "a candidate that did not run is said to be cancelled if the run was, and stopped if not" fun step =>
    step.announced.all fun notice =>
      match notice with
      | .notRun _ why => why == (if step.after.cancelRequested then .cancelled else .stopped)
      | _ => true,

  -- Everyone runs.
  stateLaw "only stopping or cancelling keeps a candidate from running" fun loop =>
    !loop.ended || loop.stopRequested || loop.cancelRequested || loop.inLine.isEmpty,

  stepLaw "after the run has ended nothing more happens" fun step =>
    !step.before.ended
      || (step.announced.isEmpty && step.after.running.isEmpty
            && step.after.inLine == step.before.inLine),

  stepLaw "asking to cancel or stop is remembered, and never taken back" fun step =>
    (!step.before.cancelRequested || step.after.cancelRequested)
      && (!step.before.stopRequested || step.after.stopRequested)
      && (step.action != .cancel || step.after.cancelRequested)
      && (step.action != .stop || step.after.stopRequested),

  stepLaw "those named as lost when the run ends are named once, and were let in" fun step =>
    step.announced.all fun notice =>
      match notice with
      | .runFinished lost =>
        lost.eraseDups.length == lost.length
          && lost.all fun name => !step.after.inLine.any (·.name == name)
      | _ => true
]

end Admission