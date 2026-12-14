import Reglur

/-!
# Which candidates may run at the same time

A test run has a line of candidates and room for a few at a time. Each
candidate says which shared resources it needs. This rulebook says who is let
in, and when.

It says what is meant, and not how any program works it out. The system it is
checked against is the run loop of the Raun test framework, where a candidate
is one of Raun's scenarios. A scenario of this rulebook, as everywhere in
Reglur, is one story about a run.

The rules, all of them:

* **Together.** Candidates may run together when every resource has room for
  those of them that use it. A candidate that wants a resource to itself is
  the only one using it.
* **Room.** No more run at once than the limit.
* **In line.** Whenever someone could be let in, the line is gone down from
  the front, and each candidate that fits beside those already in is let in.
* **Nobody is held back.** So no one is left waiting who would fit.
* **Giving back.** A candidate that is no longer running takes up no room,
  however it ended.
* **Everyone runs.** A run goes on until everyone has run. One candidate on
  its own always fits, so nobody waits for ever.
* **Stopping.** A stopped run lets no one in. A cancelled run lets no one in
  either, except that a run lets one candidate in before it heeds a
  cancellation. Whoever is running is left to finish.
* **Nobody is dropped.** Only stopping or cancelling keeps a candidate from
  running. When such a run ends, each candidate that never ran is said not to
  have run, and which of the two it was.

Taken for granted: every resource says how much room it has. A resource that
does not is a mistake in how it was written down, and Raun's build refuses
it, so no run ever has one.

How to read this file, top to bottom:

1. Resources, and what a candidate needs
2. Running together
3. Who is let in
4. The model: the rules' record of a run
5. What an action hands back and announces
6. The actions
7. What can be seen

`Laws.lean` proves that these rules keep their promises in every run.

Not described here:

* What a candidate does once it is running.
* What a candidate is said to have waited for.
* The order in which lost candidates are named when the run ends.
* A limit of 0, preflight, and running only some of the candidates.
-/

namespace Admission

/-! ## 1. Resources, and what a candidate needs -/

inductive Resource where
  | database
  | catalog
  | mail
  | desk
deriving Repr, DecidableEq, Inhabited

def Resource.all : List Resource := [.database, .catalog, .mail, .desk]

/-- How many candidates a resource has room for at once. -/
inductive Room where
  | forAny                   -- any number may share it
  | forUpTo (count : Nat)    -- at most this many may share it
deriving Repr, DecidableEq

def Resource.room : Resource → Room
  | .database => .forUpTo 1
  | .catalog => .forAny
  | .mail => .forUpTo 2
  | .desk => .forUpTo 1

inductive Mode where
  | shared
  | exclusive   -- to itself: nobody else may use the resource meanwhile
deriving Repr, DecidableEq, Inhabited

/-- One thing a candidate needs. -/
structure Use where
  resource : Resource
  mode     : Mode
deriving Repr, DecidableEq, Inhabited

structure Candidate where
  name : String
  uses : List Use
deriving Repr, DecidableEq, Inhabited

namespace Candidate

/-- Whether the candidate uses the resource at all. -/
def wants (candidate : Candidate) (resource : Resource) : Bool :=
  candidate.uses.any (·.resource == resource)

/-- Whether it wants the resource to itself. Asking both ways is asking for
it to itself. -/
def wantsToItself (candidate : Candidate) (resource : Resource) : Bool :=
  candidate.uses.contains { resource := resource, mode := .exclusive }

end Candidate

/-! ## 2. Running together -/

/-- How many of them use the resource. -/
def users (resource : Resource) (together : List Candidate) : Nat :=
  together.countP (·.wants resource)

/-- How many of them want the resource to themselves. -/
def keepers (resource : Resource) (together : List Candidate) : Nat :=
  together.countP (·.wantsToItself resource)

/-- Whether a resource has room for those of them that use it. One user
always fits. More fit only if none wants it to itself and there is room. -/
def roomFor (resource : Resource) (together : List Candidate) : Bool :=
  match resource.room with
  | .forAny => users resource together ≤ 1 || keepers resource together == 0
  | .forUpTo count =>
    users resource together ≤ 1 || (keepers resource together == 0 && users resource together ≤ count)

/-- Whether these candidates may all run at the same time. -/
def mayRunTogether (candidates : List Candidate) : Bool :=
  Resource.all.all (roomFor · candidates)

/-! ## 3. Who is let in -/

/-- Go down the line from the front. Each candidate that fits beside those
running, while fewer than `room` are, is let in, and is running for those
behind it. Gives those let in, in order. -/
def letIn (room : Nat) : (running : List Candidate) → (line : List Candidate) → List Candidate
  | _, [] => []
  | running, next :: rest =>
    if running.length < room && mayRunTogether (running ++ [next]) then
      next :: letIn room (running ++ [next]) rest
    else letIn room running rest

/-! ## 4. The model: the rules' record of a run -/

inductive Phase where
  | notBegun
  | underWay
  | ended
deriving Repr, DecidableEq, Inhabited

/-- Every scenario of this rulebook starts from a run that has not begun. -/
structure Model where
  phase      : Phase := .notBegun
  limit      : Nat := 0                 -- how many may run at once
  registered : List Candidate := []     -- every candidate, in line
  running    : List Candidate := []     -- in the order they were let in
  started    : List String := []        -- everyone ever let in
  lost       : List String := []        -- those lost while running
  cancelled  : Bool := false
  stopped    : Bool := false
deriving Repr, DecidableEq

namespace Model

/-- Those still in line: registered, and never let in. -/
def line (model : Model) : List Candidate :=
  model.registered.filter fun candidate => !model.started.contains candidate.name

/-- How many may be running once the line has been gone down now. Normally
the limit. A stopped run lets no one in, so it is however many are running. A
cancelled run is the same, except that it lets one in if no one ever was. -/
def room (model : Model) : Nat :=
  if model.stopped then model.running.length
  else if model.cancelled then (if model.started.isEmpty then min model.limit 1 else model.running.length)
  else model.limit

end Model

/-! ## 5. What an action hands back and announces -/

inductive Returned where
  | done
  | ignored   -- there was nothing for it to apply to
deriving Repr, DecidableEq

/-- Why a candidate never ran. -/
inductive Why where
  | cancelled         -- the host cancelled the run before it was let in
  | stopped           -- the host asked the run to stop before it was let in
deriving Repr, DecidableEq

/-- What a run reports as it goes. -/
inductive Notice where
  | started (name : String)
  | finished (name : String)
  /-- Said when the run ends, for each candidate that never ran, in line. -/
  | notRun (name : String) (why : Why)
  /-- The run is over. It names everyone who was lost while running. The
  names are in the order of the alphabet, because the order they were lost in
  is not described. -/
  | runFinished (lost : List String)
deriving Repr, DecidableEq

abbrev Outcome := Reglur.Outcome Model Returned Notice

def ignore (model : Model) : Outcome :=
  { returned := .ignored, announced := [], model := model }

/-- Why those that never ran did not. Cancelling is the stronger of the two:
a run both stopped and cancelled says cancelled. -/
def Model.whyNotRun (model : Model) : Why :=
  if model.cancelled then .cancelled else .stopped

/-- Let in whoever can be let in. If no one is running then, the run is over,
and says who never ran and who was lost. -/
def carryOn (model : Model) (said : List Notice) : Outcome :=
  let entering := letIn model.room model.running model.line
  let after : Model :=
    { model with running := model.running ++ entering,
                 started := model.started ++ entering.map (·.name) }
  let started := entering.map fun candidate => Notice.started candidate.name
  if after.running.isEmpty then
    { returned := .done,
      announced := said ++ started
        ++ after.line.map (fun candidate => .notRun candidate.name after.whyNotRun)
        ++ [.runFinished (after.lost.mergeSort (· ≤ ·))],
      model := { after with phase := .ended } }
  else { returned := .done, announced := said ++ started, model := after }

/-! ## 6. The actions -/

/-- Begin the run: these candidates, in this line, at most `limit` at once. A
run begins once. Names must differ. -/
@[action "begin the run, at most {limit} at once"]
def Model.run (model : Model) (limit : Nat) (candidates : List Candidate) : Outcome :=
  let names := candidates.map (·.name)
  if model.phase != .notBegun || limit == 0 || names.eraseDups.length != names.length then
    ignore model
  else carryOn { model with phase := .underWay, limit := limit, registered := candidates } []

/-- A running candidate is running no longer. -/
def Model.leaves (model : Model) (name : String) (lost : Bool) : Outcome :=
  if model.phase != .underWay || !model.running.any (·.name == name) then ignore model
  else
    carryOn
      { model with running := model.running.filter (·.name != name),
                   lost := if lost then model.lost ++ [name] else model.lost }
      (if lost then [] else [.finished name])

/-- A running candidate finishes. -/
@[action "{name} finishes"]
def Model.finish (model : Model) (name : String) : Outcome := model.leaves name false

/-- A running candidate is lost: something went wrong outside anything it
could report itself. It takes up no room any more, and the run names it when
it ends. -/
@[action "{name} faults"]
def Model.fault (model : Model) (name : String) : Outcome := model.leaves name true

/-- A running candidate ends cancelled, without finishing. That is one more
way of being lost. -/
@[action "{name} ends cancelled"]
def Model.endsCancelled (model : Model) (name : String) : Outcome := model.leaves name true

/-- The host cancels the run. -/
@[action "the host cancels the run"]
def Model.cancel (model : Model) : Outcome :=
  { returned := .done, announced := [], model := { model with cancelled := true } }

/-- The host asks the run to stop letting candidates in. -/
@[action "the host asks the run to stop"]
def Model.stop (model : Model) : Outcome :=
  { returned := .done, announced := [], model := { model with stopped := true } }

/-- Everything that can happen to a run from outside. -/
declare_actions

/-! ## 7. What can be seen -/

/-- A run, as anyone watching it can see it. -/
structure Loop where
  limit           : Nat               -- 0 until the run has begun
  running         : List Candidate    -- in the order they were let in
  inLine          : List Candidate    -- registered and never let in, in line
  startedSoFar    : Nat
  cancelRequested : Bool
  stopRequested   : Bool
  ended           : Bool
deriving Repr, DecidableEq

@[observer] def loop : Reglur.Observer Model Loop where
  name := "the run loop"
  sees model :=
    { limit := model.limit,
      running := model.running,
      inLine := model.line,
      startedSoFar := model.started.length,
      cancelRequested := model.cancelled,
      stopRequested := model.stopped,
      ended := model.phase == .ended }

end Admission
