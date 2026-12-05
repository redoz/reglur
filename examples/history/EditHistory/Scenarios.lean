import Reglur
import EditHistory.Rules

/-!
# What the edit history should do

Each scenario is one behavior: it carries out actions and says what is
expected. The build checks every expectation against the rules. The runner
then replays the same actions on the real SUT and checks, after every step,
that it did what the rules say.

A step can be asked what its action handed back, as in `let result ← undo`.
`(← announced)` is what the latest action announced, and `(← see inMemory)`
is what that observer sees right now.
-/

namespace EditHistory

open Reglur.Scenario
open Reglur (Gen)

/-! ## The scenarios -/

@[scenario "undo and redo an import"]
def undoAndRedoAnImport : Scenario Unit := do
  let result ← importPart "cube"
  expect result = .created 0
  undo
  expect (← announced) = [.undone "Import part"]
  expect (← see inMemory).project.parts = []
  redo
  expect (← see inMemory).project.parts.length = 1
  redo
  expect (← announced) = []

@[scenario "a new edit after undo throws away the redo steps"]
def newEditAfterUndo : Scenario Unit := do
  importPart "cube"
  movePart (part := 0) (x := 5) (y := 0) (z := 0)
  movePart (part := 0) (x := 10) (y := 0) (z := 0)
  undo
  undo
  expect (← see inMemory).redoLabel = some "Transform part"
  duplicatePart 0
  expect (← announced) = [.committed "Duplicate part" 2 false]
  expect (← see inMemory).redoLabel = none
  redo
  expect (← announced) = []

@[scenario "jumping keeps every edit"]
def jumpingKeepsEveryEdit : Scenario Unit := do
  importPart "cube"
  movePart (part := 0) (x := 5) (y := 0) (z := 0)
  removePart 0
  jumpTo 0
  expect (← see inMemory).editCount = 3
  expect (← see inMemory).project.parts = []
  jumpTo 3
  jumpTo 1
  jumpTo 1
  expect (← announced) = []
  let result ← jumpTo 4
  expect result = .refused "Unknown history position"

@[scenario "the project takes its first part's name once"]
def firstPartNamesTheProject : Scenario Unit := do
  importPart "Untitled"
  removePart 0
  importPart "gear"
  expect (← see inMemory).project.name = "gear"
  removePart 1
  importPart "lid"
  expect (← see inMemory).project.name = "gear"

@[scenario "positions at and past the limit"]
def positionsAtTheLimit : Scenario Unit := do
  importPart "cube"
  let result ← movePart (part := 0) (x := 1000000) (y := -1000000) (z := 0)
  expect result = .ok
  let result ← duplicatePart 0
  expect result = .refused "Invalid part transform"
  let result ← movePart (part := 0) (x := 1000001) (y := 0) (z := 0)
  expect result = .refused "Invalid part transform"
  let result ← movePart (part := 7) (x := 0) (y := 0) (z := 1000001)
  expect result = .refused "Invalid part transform"
  movePart (part := 0) (x := 999990) (y := 0) (z := 0)
  let result ← duplicatePart 0
  expect result = .created 1

@[scenario "saved, then undo and redo"]
def savedThenUndoAndRedo : Scenario Unit := do
  importPart "cube"
  markSaved
  expect !(← see inMemory).unsaved
  movePart (part := 0) (x := 5) (y := 0) (z := 0)
  markSaved
  undo
  redo
  expect (← see inMemory).unsaved
  markSaved
  movePart (part := 0) (x := 5) (y := 0) (z := 0)
  expect (← announced) = []
  expect !(← see inMemory).unsaved

/-- Fill the history to its limit, go one past it, and carry on. Saving and
reopening after each of the first thousand steps would be too slow. -/
@[scenario "the history fills up and restarts"]
def historyFillsUp : Scenario Unit := do
  quickly do
    importPart "cube"
    for step in [1:maxEdits] do
      movePart (part := 0) (x := step) (y := 0) (z := 0)
  expect (← see inMemory).editCount = maxEdits
  movePart (part := 0) (x := 0) (y := 5) (z := 0)
  expect (← announced) = [.committed "Transform part" 0 true]
  expect (← see inMemory).editCount = 0
  undo
  movePart (part := 0) (x := 0) (y := 6) (z := 0)
  undo
  redo
  jumpTo 0

/-! ## Picked at random

How to choose the next action, given the session so far. The numbers are
weights: an action with weight 25 is picked 25 times in 100. -/

def partNames : List String := ["cube", "gear", "bracket", "lid", "Untitled"]
def usualCoordinates : List Int := [-20, -10, 0, 5, 10, 25]
def edgeCoordinates : List Int := [1000000, -1000000, 1000001, -1000001, 999995]

/-- Mostly ordinary values, sometimes the value it already has (so the move
changes nothing), sometimes a value at or past the limit. -/
def pickCoordinate (currentValue : Int) : Gen Int :=
  Gen.weighted
    [ (84, Gen.oneOf usualCoordinates),
      (10, pure currentValue),
      (6, Gen.oneOf edgeCoordinates) ]

/-- Mostly a part that exists, sometimes one that was removed or never made. -/
def pickPart (s : Session) : Gen Nat := do
  let present := s.current.parts.map (·.id)
  let anyNumber ← Gen.chance 15
  if present.isEmpty || anyNumber then Gen.below (s.nextPartId + 2)
  else Gen.oneOf present

def pickMove (s : Session) : Gen Action := do
  let part ← pickPart s
  let here := (s.current.find part).getD { id := part, name := "", x := 0, y := 0, z := 0 }
  return .movePart (part := part) (x := ← pickCoordinate here.x) (y := ← pickCoordinate here.y)
    (z := ← pickCoordinate here.z)

def pickNextAction (s : Session) : Gen Action :=
  Gen.weighted
    [ (15, do return .importPart (← Gen.oneOf partNames)),
      (25, pickMove s),
      (10, do return .duplicatePart (← pickPart s)),
      (8, do return .removePart (← pickPart s)),
      (15, pure .undo),
      (10, pure .redo),
      (10, do return .jumpTo (← Gen.below (s.edits.length + 2))),
      (7, pure .markSaved) ]

end EditHistory
