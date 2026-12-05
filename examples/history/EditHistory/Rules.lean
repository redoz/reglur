import Reglur
import EditHistory.Project

/-!
# Editing a project, and its edit history

How to read this file, top to bottom:

1. The model: the rules' record of what the SUT remembers
2. What each action hands back and announces
3. The actions
4. Who can see what
5. Examples (checked every time the file is built)

The things that must always be true are in `Laws.lean`.

Rust: `ProjectSession` in `crates/smira-project/src/session.rs`.

    here             in Rust
    start            history.base
    edits            history.entries
    position         history.cursor
    current          document
    Note             HistoryAction
    commit           commit
    jumpTo           seek_history

Not described here yet:

* Checking the rest of a project's contents before switching to it.
* Restarting the history because it has grown too large in bytes. Only the
  limit on the number of edits is described.
* Rotating, scaling and stretching a part. `movePart` only moves it.
* The guards in `ProjectController`: edits from an out-of-date screen, and
  edits while a file operation is running.
-/

namespace EditHistory

/-! ## 1. The model: the rules' record of what the SUT remembers

Here the model is called `Session`. -/

/-- One step in the history. -/
structure Edit where
  label  : String    -- shown to the user, e.g. "Transform part"
  before : Project   -- the project just before this edit
  after  : Project   -- the project just after this edit
deriving Repr, DecidableEq

structure Session where
  start         : Project     -- where the kept history begins
  edits         : List Edit   -- every kept edit, oldest first
  position      : Nat         -- how many of those edits are applied right now
  current       : Project     -- the project as the user sees it
  revision      : Nat         -- goes up by one on every real change
  savedRevision : Nat         -- the revision that was last written to disk
  nextPartId    : Nat         -- the number the next new part will get
deriving Repr, DecidableEq

/-- The history never keeps more than this many edits. -/
def maxEdits : Nat := 1000

namespace Session

/-- The model every scenario starts from: a new, empty project, as a freshly
started SUT should have. -/
def blank : Session :=
  { start := Project.empty, edits := [], position := 0, current := Project.empty,
    revision := 0, savedRevision := 0, nextPartId := 0 }

def canUndo (s : Session) : Bool := s.position > 0
def canRedo (s : Session) : Bool := s.position < s.edits.length
def unsaved (s : Session) : Bool := s.revision != s.savedRevision

/-- The name and the project at a position in history. Position 0 is the start;
position 3 means "after the third edit". -/
def stateAt (s : Session) (position : Nat) : Option (String × Project) :=
  if position = 0 then some ("Start of retained history", s.start)
  else (s.edits[position - 1]?).map fun edit => (edit.label, edit.after)

def projectAt (s : Session) (position : Nat) : Option Project :=
  (s.stateAt position).map (·.2)

end Session

/-! ## 2. What each action hands back and announces -/

inductive Returned where
  | ok
  | created (part : Nat)       -- the number of the part that was just made
  | refused (reason : String)
deriving Repr, DecidableEq

/-- What the SUT announces after a change to the history. -/
inductive Note where
  | committed (label : String) (discardedRedo : Nat) (historyRestarted : Bool)
  | undone (label : String)
  | redone (label : String)
  | moved (fromPosition toPosition : Nat) (label : String)
deriving Repr, DecidableEq

/-- What an action hands back, what it announces, and the session it leaves. -/
abbrev Outcome := Reglur.Outcome Session Returned Note

def nothingHappens (s : Session) : Outcome :=
  { returned := .ok, announced := [], model := s }

def refuse (s : Session) (reason : String) : Outcome :=
  { returned := .refused reason, announced := [], model := s }

/-! ## 3. The actions -/

/-- Record a change to the project as one step in the history. Every editing
action below ends here.

* A change that changes nothing is ignored.
* Any redo steps are thrown away.
* If the history is already full, it restarts from the changed project, so the
  older steps can no longer be undone. -/
def commit (s : Session) (label : String) (changed : Project) : Outcome :=
  if changed = s.current then nothingHappens s
  else
    let kept := s.edits.take s.position
    let discardedRedo := s.edits.length - s.position
    let historyFull : Bool := kept.length ≥ maxEdits
    let edit : Edit := { label := label, before := s.current, after := changed }
    { returned := .ok,
      announced := [.committed label discardedRedo historyFull],
      model :=
        if historyFull then
          { s with start := changed, edits := [], position := 0,
                   current := changed, revision := s.revision + 1 }
        else
          { s with edits := kept ++ [edit], position := kept.length + 1,
                   current := changed, revision := s.revision + 1 } }

/-- For actions that make a part: hand back the new part's number, and use
that number up. -/
def creating (part : Nat) (o : Outcome) : Outcome :=
  { o with returned := .created part,
           model := { o.model with nextPartId := part + 1 } }

/-- Import a part from a file. It lands at the origin. -/
@[action "import a part called {name}"]
def Session.importPart (s : Session) (name : String) : Outcome :=
  creating s.nextPartId (commit s "Import part" (s.current.withImported s.nextPartId name))

/-- Move a part. A position too far out is refused before anything else is
looked at, even if the part does not exist. -/
@[action "move part {part} to {x}, {y}, {z}"]
def Session.movePart (s : Session) (part : Nat) (x y z : Int) : Outcome :=
  if tooFar x || tooFar y || tooFar z then refuse s "Invalid part transform"
  else
    match s.current.find part with
    | none => refuse s "Part no longer exists"
    | some _ => commit s "Transform part" (s.current.withMoved part x y z)

/-- Copy a part. The copy sits 10 mm along x and y from the original, and is
refused if that would put it too far out. -/
@[action "duplicate part {part}"]
def Session.duplicatePart (s : Session) (part : Nat) : Outcome :=
  match s.current.find part with
  | none => refuse s "Part no longer exists"
  | some original =>
    if tooFar (original.x + 10) || tooFar (original.y + 10) then
      refuse s "Invalid part transform"
    else
      creating s.nextPartId
        (commit s "Duplicate part" (s.current.withCopy s.nextPartId original))

@[action "remove part {part}"]
def Session.removePart (s : Session) (part : Nat) : Outcome :=
  match s.current.find part with
  | none => refuse s "Part no longer exists"
  | some _ => commit s "Remove part" (s.current.without part)

/-- Undo: step back one edit. With nothing to undo, nothing happens. -/
@[action "undo"]
def Session.undo (s : Session) : Outcome :=
  if s.position = 0 then nothingHappens s
  else
    match s.edits[s.position - 1]? with
    -- Cannot happen in a sound session. The Rust code would crash here rather
    -- than refuse, because it reads the edit without checking it exists.
    | none => refuse s "History position out of range"
    | some edit =>
      if edit.after ≠ s.current then refuse s "History preimage mismatch"
      else
        { returned := .ok,
          announced := [.undone edit.label],
          model := { s with current := edit.before, position := s.position - 1,
                            revision := s.revision + 1 } }

/-- Redo: step forward one edit. With nothing to redo, nothing happens. -/
@[action "redo"]
def Session.redo (s : Session) : Outcome :=
  match s.edits[s.position]? with
  | none => nothingHappens s
  | some edit =>
    if edit.before ≠ s.current then refuse s "History preimage mismatch"
    else
      { returned := .ok,
        announced := [.redone edit.label],
        model := { s with current := edit.after, position := s.position + 1,
                          revision := s.revision + 1 } }

/-- Jump straight to a position in history.

* All edits are kept, so everything after the new position can still be redone.
* Jumping to where you already are does nothing.
* However far the jump, it counts as one change. -/
@[action "jump to position {position}"]
def Session.jumpTo (s : Session) (position : Nat) : Outcome :=
  match s.stateAt position with
  | none => refuse s "Unknown history position"
  | some (label, target) =>
    if position = s.position then nothingHappens s
    else if s.projectAt s.position ≠ some s.current then
      refuse s "History preimage mismatch"
    else
      { returned := .ok,
        announced := [.moved s.position position label],
        model := { s with current := target, position := position,
                          revision := s.revision + 1 } }

/-- The project has just been written to disk as it stands. -/
@[action "mark the project as saved"]
def Session.markSaved (s : Session) : Outcome :=
  { returned := .ok, announced := [],
    model := { s with savedRevision := s.revision } }

/-- Every action in one list. Scenarios are made of these, and every driver
must be able to carry out each one on the real SUT. -/
declare_actions starting from Session.blank

/-! ## 4. Who can see what

What the SUT remembers cannot be seen from outside. Each observer below says
what can, and every driver has to report it after each step. -/

/-- What can be read from the session the SUT is holding. -/
structure InMemory where
  project   : Project
  position  : Nat
  editCount : Nat
  undoLabel : Option String   -- the edit that undo would take back, if any
  redoLabel : Option String   -- the edit that redo would bring back, if any
  revision  : Nat
  unsaved   : Bool
deriving Repr, DecidableEq

@[observer] def inMemory : Reglur.Observer Session InMemory where
  name := "the session in memory"
  sees s :=
    { project := s.current,
      position := s.position,
      editCount := s.edits.length,
      undoLabel := if s.position = 0 then none else (s.edits[s.position - 1]?).map (·.label),
      redoLabel := (s.edits[s.position]?).map (·.label),
      revision := s.revision,
      unsaved := s.unsaved }

/-- What comes back when the project is saved and the saved file is opened
again. The revision counter is not stored, so it cannot be seen here, and
neither can whether there are unsaved changes. -/
structure Reopened where
  project   : Project
  position  : Nat
  editCount : Nat
  undoLabel : Option String
  redoLabel : Option String
deriving Repr, DecidableEq

/-- Slow, so the long setups skip it. -/
@[observer] def savedFile : Reglur.Observer Session Reopened where
  name := "the saved project, reopened"
  slow := true
  sees s :=
    let now := inMemory.sees s
    { project := now.project, position := now.position, editCount := now.editCount,
      undoLabel := now.undoLabel, redoLabel := now.redoLabel }

/-! ## 5. Examples

Each `#guard` line is checked when the file is built. If one is false, the
build fails. These look inside the session, which scenarios cannot do. -/

open Session

/-- Carry out several actions in a row and return the session that leaves. -/
def after (s : Session) (actions : List Action) : Session :=
  Reglur.after perform s actions

def cube : Part := { id := 0, name := "cube", x := 0, y := 0, z := 0 }

-- Importing into a new project adds the part at the origin and names the
-- project after it.
def imported : Session := after blank [.importPart "cube"]

#guard (perform blank (.importPart "cube")).returned == Returned.created 0
#guard (perform blank (.importPart "cube")).announced
         == [Note.committed "Import part" 0 false]
#guard imported.current == { name := "cube", parts := [cube] }
#guard imported.unsaved

-- A second import keeps the project's name.
#guard (after imported [.importPart "gear"]).current.name == "cube"

-- Moving a part is one edit, and can be undone.
def moved : Session := after imported [.movePart 0 5 0 0]

#guard moved.current.parts == [{ cube with x := 5 }]
#guard moved.position == 2
#guard moved.canUndo
#guard !moved.canRedo

-- Undo takes back the last edit and says which one.
#guard moved.undo.announced == [Note.undone "Transform part"]
#guard moved.undo.model.current == imported.current
#guard moved.undo.model.canRedo

-- Undo with nothing to undo, and redo with nothing to redo, do nothing.
#guard blank.undo == nothingHappens blank
#guard moved.redo == nothingHappens moved

-- Moving a part to where it already is does nothing.
#guard moved.movePart 0 5 0 0 == nothingHappens moved

-- A new edit after an undo throws away the redo step.
def branched : Outcome := perform (after moved [.undo]) (.duplicatePart 0)

#guard branched.returned == Returned.created 1
#guard branched.announced == [Note.committed "Duplicate part" 1 false]
#guard !branched.model.canRedo
#guard branched.model.current.parts
         == [cube, { id := 1, name := "cube copy", x := 10, y := 10, z := 0 }]

-- Part numbers are never reused, even after the part that had one is undone.
#guard (perform (after imported [.undo]) (.importPart "gear")).returned
         == Returned.created 1

-- Jumping to the start keeps both edits, so both can be redone.
#guard (moved.jumpTo 0).announced == [Note.moved 2 0 "Start of retained history"]
#guard (moved.jumpTo 0).model.current == Project.empty
#guard (moved.jumpTo 0).model.edits == moved.edits
#guard (moved.jumpTo 0).model.revision == moved.revision + 1

-- Jumping to where you already are does nothing.
#guard moved.jumpTo 2 == nothingHappens moved

-- Refusals change nothing.
#guard moved.jumpTo 7 == refuse moved "Unknown history position"
#guard moved.removePart 9 == refuse moved "Part no longer exists"
#guard moved.movePart 0 1000001 0 0 == refuse moved "Invalid part transform"
#guard moved.movePart 9 1000001 0 0 == refuse moved "Invalid part transform"

-- A part may sit exactly at the limit, but then it cannot be copied.
def atTheEdge : Session := after imported [.movePart 0 1000000 0 0]

#guard atTheEdge.current.parts == [{ cube with x := 1000000 }]
#guard atTheEdge.duplicatePart 0 == refuse atTheEdge "Invalid part transform"

-- Saving clears "unsaved". Undo then redo brings the project back exactly,
-- but it still counts as unsaved.
def saved : Session := after moved [.markSaved]

#guard !saved.unsaved
#guard (after saved [.undo, .redo]).current == saved.current
#guard (after saved [.undo, .redo]).unsaved

-- What the session in memory shows after undoing the move.
#guard inMemory.sees moved.undo.model ==
  { project := { name := "cube", parts := [cube] }, position := 1, editCount := 2,
    undoLabel := some "Import part", redoLabel := some "Transform part",
    revision := 3, unsaved := true }

end EditHistory
