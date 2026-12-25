import Reglur
import Admission.Rules

/-!
# What a run should do

Each scenario is one story about a run: it begins, candidates finish or are
lost, the host may cancel or stop it. After each step the story says what the
run announced and what can be seen of it.

`(← announced)` is what the latest step made the run announce, in order.
`(← see loop)` is the run as it can be seen right now.

How to read this file, top to bottom:

1. Words for writing a run down
2. Room
3. Resources
4. The line
5. Candidates that are lost
6. Cancelling and stopping
7. How to pick actions for random scenarios
-/

namespace Admission

open Reglur.Scenario
open Resource Notice Why

/-! ## 1. Words for writing a run down -/

/-- A candidate, and what it needs. -/
def candidate (name : String) (uses : List Use := []) : Candidate := { name := name, uses := uses }

def exclusive (resource : Resource) : Use := { resource := resource, mode := .exclusive }
def shared (resource : Resource) : Use := { resource := resource, mode := .shared }

def names (candidates : List Candidate) : List String := candidates.map (·.name)

/-! ## 2. Room -/

@[scenario "candidates that need nothing start together, from the front of the line"]
def nothingNeeded : Scenario Unit := do
  run (limit := 3) (candidates := [candidate "a", candidate "b", candidate "c"])
  expect (← announced) = [started "a", started "b", started "c"]
  expect names (← see loop).running = ["a", "b", "c"]

@[scenario "no more run at once than the limit"]
def theLimit : Scenario Unit := do
  run (limit := 2) (candidates := [candidate "a", candidate "b", candidate "c"])
  expect (← announced) = [started "a", started "b"]
  expect names (← see loop).inLine = ["c"]
  finish "a"
  expect (← announced) = [finished "a", started "c"]

/--
Nothing but stopping or cancelling keeps a candidate from running, so
this run has no one to name when it ends.
-/
@[scenario "the run ends when the last candidate finishes"]
def theEnd : Scenario Unit := do
  run (limit := 2) (candidates := [candidate "a", candidate "b"])
  finish "b"
  expect (← announced) = [finished "b"]
  expect !(← see loop).ended
  finish "a"
  expect (← announced) = [finished "a", runFinished []]
  expect (← see loop).ended

/-! ## 3. Resources -/

@[scenario "two that want the database to themselves take turns"]
def takingTurns : Scenario Unit := do
  run (limit := 2)
    (candidates := [candidate "a" [exclusive database], candidate "b" [exclusive database]])
  expect (← announced) = [started "a"]
  finish "a"
  expect (← announced) = [finished "a", started "b"]

/-- The database has room for one. Sharing it still takes that room. -/
@[scenario "sharing a resource with room for one still takes the room"]
def roomForOne : Scenario Unit := do
  run (limit := 2)
    (candidates := [candidate "a" [shared database], candidate "b" [shared database]])
  expect (← announced) = [started "a"]

@[scenario "any number share the catalog"]
def manySharers : Scenario Unit := do
  run (limit := 3)
    (candidates := [
      candidate "a" [shared catalog], candidate "b" [shared catalog], candidate "c" [shared catalog]
    ])
  expect names (← see loop).running = ["a", "b", "c"]

@[scenario "the mail has room for two"]
def roomForTwo : Scenario Unit := do
  run (limit := 3)
    (candidates :=
      [candidate "a" [shared mail], candidate "b" [shared mail], candidate "c" [shared mail]])
  expect (← announced) = [started "a", started "b"]
  finish "a"
  expect (← announced) = [finished "a", started "c"]

@[scenario "the smallest pool has room for one"]
def poolOfOne : Scenario Unit := do
  run (limit := 2) (candidates := [candidate "a" [shared desk], candidate "b" [shared desk]])
  expect (← announced) = [started "a"]
  finish "a"
  expect (← announced) = [finished "a", started "b"]

@[scenario "one that wants a resource to itself waits for everyone sharing it"]
def waitsForEverySharer : Scenario Unit := do
  run (limit := 3)
    (candidates := [
      candidate "a" [shared catalog], candidate "b" [shared catalog],
      candidate "w" [exclusive catalog]
    ])
  expect (← announced) = [started "a", started "b"]
  finish "a"
  expect (← announced) = [finished "a"]
  finish "b"
  expect (← announced) = [finished "b", started "w"]

@[scenario "while one has a resource to itself, nobody else uses it"]
def keptOut : Scenario Unit := do
  run (limit := 3)
    (candidates :=
      [candidate "w" [exclusive mail], candidate "a" [shared mail], candidate "b" [exclusive mail]])
  expect (← announced) = [started "w"]
  finish "w"
  expect (← announced) = [finished "w", started "a"]

/--
"a" asks for the mail three times over, once to itself. That is one need,
and to itself.
-/
@[scenario "asking for a resource twice is asking once, and to itself wins"]
def askingTwice : Scenario Unit := do
  run (limit := 2)
    (candidates :=
      [candidate "a" [shared mail, exclusive mail, shared mail], candidate "b" [shared mail]])
  expect (← announced) = [started "a"]

/-! ## 4. The line -/

/--
"w" is second in line and does not fit while "a" shares the catalog. "r"
is third, fits, and is let in ahead of it. Nothing holds a place for "w".
-/
@[scenario "a candidate further back is let in ahead of one that does not fit"]
def lettingPast : Scenario Unit := do
  run (limit := 3)
    (candidates := [
      candidate "a" [shared catalog], candidate "w" [exclusive catalog],
      candidate "r" [shared catalog]
    ])
  expect (← announced) = [started "a", started "r"]
  finish "a"
  expect (← announced) = [finished "a"]
  finish "r"
  expect (← announced) = [finished "r", started "w"]

/--
"b" needs the mail and the database. The mail is free and the database is
not, so "b" does not fit, and it takes up none of the mail while it waits:
both places go to "c" and "d".
-/
@[scenario "a candidate that does not fit takes up no room while it waits"]
def noRoomTaken : Scenario Unit := do
  run (limit := 4)
    (candidates := [
      candidate "a" [exclusive database], candidate "b" [shared mail, exclusive database],
      candidate "c" [shared mail], candidate "d" [shared mail]
    ])
  expect (← announced) = [started "a", started "c", started "d"]
  finish "a"
  expect (← announced) = [finished "a"]
  finish "c"
  expect (← announced) = [finished "c", started "b"]

/-- Of two that could both be let in, the one nearer the front is. -/
@[scenario "when there is room for one more, the one nearer the front gets it"]
def nearerTheFront : Scenario Unit := do
  run (limit := 1) (candidates := [candidate "a", candidate "b", candidate "c"])
  finish "a"
  expect (← announced) = [finished "a", started "b"]

/-! ## 5. Candidates that are lost -/

/--
A candidate that faults has no "finished". The room it took is free at
once, and the run names it when it ends.
-/
@[scenario "a candidate that faults takes up no room any more"]
def faulting : Scenario Unit := do
  run (limit := 2)
    (candidates := [candidate "a" [exclusive database], candidate "b" [exclusive database]])
  fault "a"
  expect (← announced) = [started "b"]
  finish "b"
  expect (← announced) = [finished "b", runFinished ["a"]]

@[scenario "a candidate that ends cancelled is lost like one that faults"]
def endingCancelled : Scenario Unit := do
  run (limit := 3)
    (candidates :=
      [candidate "a" [exclusive database], candidate "b", candidate "c" [exclusive database]])
  fault "a"
  expect (← announced) = [started "c"]
  endsCancelled "b"
  expect (← announced) = []
  finish "c"
  expect (← announced) = [finished "c", runFinished ["a", "b"]]

/-! ## 6. Cancelling and stopping -/

/-- "b" and "c" never run. The run says so when it ends. -/
@[scenario "a cancelled run lets no one new in and lets the running finish"]
def cancelling : Scenario Unit := do
  run (limit := 1) (candidates := [candidate "a", candidate "b", candidate "c"])
  cancel
  expect (← announced) = []
  expect names (← see loop).running = ["a"]
  finish "a"
  expect (← announced) = [finished "a", notRun "b" cancelled, notRun "c" cancelled, runFinished []]

@[scenario "a run cancelled before it begins still lets one candidate in"]
def cancelledBeforehand : Scenario Unit := do
  cancel
  run (limit := 3) (candidates := [candidate "a", candidate "b", candidate "c"])
  expect (← announced) = [started "a"]
  finish "a"
  expect (← announced) = [finished "a", notRun "b" cancelled, notRun "c" cancelled, runFinished []]

@[scenario "a stopped run lets no one new in and lets the running finish"]
def stopping : Scenario Unit := do
  run (limit := 1) (candidates := [candidate "a", candidate "b"])
  stop
  finish "a"
  expect (← announced) = [finished "a", notRun "b" stopped, runFinished []]

/-- Unlike a cancelled run, which lets one in. -/
@[scenario "a run stopped before it begins lets no one in at all"]
def stoppedBeforehand : Scenario Unit := do
  stop
  run (limit := 2) (candidates := [candidate "a", candidate "b"])
  expect (← announced) = [notRun "a" stopped, notRun "b" stopped, runFinished []]
  expect (← see loop).ended

@[scenario "a run both stopped and cancelled says cancelled"]
def stoppedAndCancelled : Scenario Unit := do
  run (limit := 1) (candidates := [candidate "a", candidate "b"])
  stop
  cancel
  finish "a"
  expect (← announced) = [finished "a", notRun "b" cancelled, runFinished []]

@[scenario "what does not apply is ignored"]
def ignored : Scenario Unit := do
  let early ← finish "a"
  expect early = .ignored
  run (limit := 1) (candidates := [candidate "a", candidate "b"])
  let twice ← run (limit := 2) (candidates := [candidate "c"])
  expect twice = .ignored
  let waiting ← finish "b"
  expect waiting = .ignored
  expect names (← see loop).running = ["a"]

/-!
## 7. Picked at random

How to choose the next action, given where the run has got to. The numbers
are weights.
-/

open Reglur (Gen)

def pickUse : Gen Use := do
  let resource ←
    Gen.weighted [(4, pure database), (4, pure catalog), (4, pure mail), (3, pure desk)]
  let mode ← Gen.oneOf [Mode.shared, Mode.shared, Mode.exclusive]
  return { resource := resource, mode := mode }

/-- Up to three needs, often none. -/
def pickCandidate (name : String) : Gen Candidate := do
  let count ← Gen.oneOf [0, 1, 1, 2, 3]
  let uses ← (List.range count).mapM fun _ => pickUse
  return { name := name, uses := uses }

/-- Two to seven candidates, one to three at once. -/
def pickRun : Gen Action := do
  let limit := (← Gen.below 3) + 1
  let count := (← Gen.below 6) + 2
  let candidates ← (["a", "b", "c", "d", "e", "f", "g"].take count).mapM pickCandidate
  return .run limit candidates

def pickNextAction (model : Model) : Gen Action :=
  match model.phase with
  | .notBegun => Gen.weighted [(18, pickRun), (1, pure .cancel), (1, pure .stop)]
  | .underWay =>
    let running := model.running.map (·.name)
    Gen.weighted [
      (14, do return .finish (← Gen.oneOf running)),
      (2, do return .fault (← Gen.oneOf running)),
      (1, do return .endsCancelled (← Gen.oneOf running)),
      (1, pure .cancel),
      (1, pure .stop),
      (1, pure (.finish "nobody"))
    ]
  | .ended => Gen.oneOf [.finish "a", .cancel, .stop]

end Admission
