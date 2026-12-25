import Reglur

/-!
# Own names: names the scenario chooses

What an own name looks like before the runner marks it, how it is marked with
the run's text, and that the rules and a driver each see what they should.
-/

namespace ReglurTests.OwnNames

open Lean Reglur

abbrev Guest := Reglur.OwnName "guest"

def jane : Guest := "Jane"

-- Plain text is an own name, and two with the same text are the same.
#guard jane == ("Jane" : Guest)
#guard jane != ("Omar" : Guest)
#guard toString jane == "Jane"

/-! ## How an own name is written, and marked -/

#guard (toJson jane).compress == "{\"$own\":{\"kind\":\"guest\",\"text\":\"Jane\"}}"
#guard ownNameIn (toJson jane) == some "Jane"
#guard ownNameIn (Json.str "Jane") == none

#guard (markOwnNames "k7f3q2-014" (toJson jane)).compress == "\"Jane-k7f3q2-014\""
-- With no run, as in a report, the name stays as written.
#guard (markOwnNames "" (toJson jane)).compress == "\"Jane\""
#guard shown jane == "Jane"

-- Inside structures and lists, wherever one is. Other text is left alone.
#guard (markOwnNames "r1"
    (Json.mkObj [("guests", toJson [jane, ("Omar" : Guest)]), ("note", "Jane")])).compress
  == "{\"guests\":[\"Jane-r1\",\"Omar-r1\"],\"note\":\"Jane\"}"

/-! ## In a rulebook -/

structure Model where
  seated : List Guest := []
deriving Repr, DecidableEq

inductive Returned where
  | seated (guest : Guest)
  | alreadyThere
deriving Repr, DecidableEq

abbrev Outcome := Reglur.Outcome Model Returned Guest

set_option linter.unusedVariables false in
/-- Seat a guest. The note is plain text, to show that it travels as written. -/
@[action "seat {guest}"]
def Model.seat (model : Model) (guest : Guest) (note : String) : Outcome :=
  if model.seated.contains guest then {
    returned := .alreadyThere
    announced := []
    model := model
  }
  else {
    returned := .seated guest
    announced := [guest]
    model := { seated := model.seated ++ [guest] }
  }

declare_actions

structure Room where
  seated : List Guest
deriving Repr, DecidableEq

@[observer]
def room : Reglur.Observer Model Room where
  name := "the room"
  sees model := { seated := model.seated }

open Reglur.Scenario

@[scenario "a guest is seated once"]
def seatedOnce : Scenario Unit := do
  let result ← seat (guest := "Jane") (note := "Jane")
  expect result = .seated "Jane"
  expect (← announced) = ["Jane"]
  expect (← see room).seated = ["Jane"]
  let again ← seat (guest := "Jane") (note := "by the window")
  expect again = .alreadyThere

declare_rulebook "seating"

def vocabulary : Json := (Json.parse (rulebook.vocabulary.getD "")).toOption.getD Json.null

-- To a driver an own name is text.
#guard (vocabulary.getObjValD "types" |>.getObjValD "Room").compress
  == "{\"record\":[{\"name\":\"seated\",\"type\":{\"list\":\"string\"}}]}"

-- A step's title shows the name as the scenario wrote it.
#guard rulebook.title (.seat "Jane" "x") == some "seat Jane"

def fresh : Possibility Model := { model := Model.fresh, names := [] }

def seatJane : Step Action := .one (.seat "Jane" "Jane") true

-- What is sent and what is expected back carry the run's text. The note is
-- plain text, and travels as written.
#guard (rulebook.foresee fresh seatJane [0] "r7").1.compress
  == "{\"perform\":{\"action\":{\"seat\":{\"guest\":\"Jane-r7\",\"note\":\"Jane\"}},\"thorough\":true}}"
#guard (rulebook.foresee fresh seatJane [0] "r7").2.1.compress
  == "{\"seated\":{\"guest\":\"Jane-r7\"}}"
#guard (rulebook.foresee fresh seatJane [0] "r7").2.2.1.compress == "[\"Jane-r7\"]"

end ReglurTests.OwnNames
