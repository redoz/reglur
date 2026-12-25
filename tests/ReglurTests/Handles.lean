import Reglur

/-!
# Handles: names the system under test chooses

What a handle looks like before the runner translates it, how the runner
learns the SUT's names, and what it then expects and sends.
-/

namespace ReglurTests.Handles

open Lean Reglur

abbrev Ticket := Reglur.Handle "ticket"
abbrev Seat := Reglur.Handle "seat"

def first : Ticket := 1
def second : Ticket := 2

/-! ## How a handle is written -/

#guard (toJson first).compress == "{\"$handle\":{\"index\":1,\"kind\":\"ticket\"}}"
#guard handleIn (toJson first) == some ("ticket", 1)
#guard handleIn (Json.mkObj [("index", (1 : Nat))]) == none
#guard handleIn (Json.str "ticket") == none

-- In a report a handle reads as the rules count it.
#guard shown first == "1"
#guard toString second == "2"
#guard first != second

/-! ## Learning names -/

def tickets : Json := toJson [first, second]

def learned : Names := Names.learn [] tickets (Json.arr #["T-70", "T-90"])

#guard learned.lookup ("ticket", 1) == some "T-70"
#guard learned.lookup ("ticket", 2) == some "T-90"
#guard (learned.fill Names.yetToBeNamed tickets).compress == "[\"T-70\",\"T-90\"]"

-- A name is learned once: what the SUT shows later does not change it.
#guard (Names.learn learned tickets (Json.arr #["T-1", "T-2"])).lookup ("ticket", 1) == some "T-70"

-- Two handles cannot share a name, so the second stays without one.
def sharing : Names := Names.learn [] tickets (Json.arr #["T-70", "T-70"])

#guard sharing.lookup ("ticket", 2) == none
#guard (sharing.fill Names.yetToBeNamed tickets).compress == "[\"T-70\",\"(a new ticket)\"]"

-- Handles of different kinds are told apart, and may have the same name.
def mixed : Json := Json.mkObj [("ticket", toJson first), ("seat", toJson (1 : Seat))]

def bothKinds : Names := Names.learn [] mixed (Json.mkObj [("ticket", "A"), ("seat", "A")])

#guard bothKinds.lookup ("ticket", 1) == some "A"
#guard bothKinds.lookup ("seat", 1) == some "A"

-- Only text can be a name.
#guard (Names.learn [] (toJson first) (toJson (5 : Nat))).isEmpty

-- Names are found inside structures and lists, wherever the rules expect one.
def nested : Json := Json.mkObj [("held", Json.arr #[Json.mkObj [("ticket", toJson second)]])]

#guard
  (Names.learn [] nested (Json.mkObj [("held", Json.arr #[Json.mkObj [("ticket", "T-2")]])])).lookup
      ("ticket", 2)
    == some "T-2"

/-! ## What a driver is sent -/

#guard (learned.fill Names.neverNamed (toJson first)).compress == "\"T-70\""
-- A handle the SUT never named is sent as text that is nobody's name.
#guard (learned.fill Names.neverNamed (toJson (7 : Ticket))).compress == "\"?ticket-7\""

/-! ## Checking an answer -/

def answer (returned latest : String) : Json :=
  Json.mkObj [(
    "performed",
    Json.mkObj [
      ("returned", returned), ("announced", Json.arr #[]),
      (
        "sightings",
        Json.arr #[Json.mkObj [("observer", "the desk"), ("view", Json.mkObj [("latest", latest)])]]
      )
    ]
  )]

def expectedView : Json := Json.mkObj [("latest", toJson first)]

def check (names : Names) (reply : Json) : Except String (Names × Option Mismatch) :=
  checkAnswer names (toJson first) (Json.arr #[]) [("the desk", expectedView)] reply

-- The name is learned from what was handed back, and then expected of the observer.
#guard match check [] (answer "T-5" "T-5") with
  | .ok (names, none) => names.lookup ("ticket", 1) == some "T-5"
  | _ => false

#guard match check [] (answer "T-5" "T-6") with
  | .ok (_, some mismatch) =>
    mismatch.what == "latest" && mismatch.expected.compress == "\"T-5\""
      && mismatch.actual.compress == "\"T-6\""
  | _ => false

-- A name learned in an earlier step is expected in this one.
#guard match check [(("ticket", 1), "T-4")] (answer "T-5" "T-5") with
  | .ok (_, some mismatch) =>
    mismatch.what == "what it handed back" && mismatch.expected.compress == "\"T-4\""
  | _ => false

/-! ## In the vocabulary -/

structure Model where
  issued : Nat := 0
deriving Repr, DecidableEq

inductive Returned where
  | issued (ticket : Ticket)
deriving Repr, DecidableEq

abbrev Outcome := Reglur.Outcome Model Returned Reglur.Silent

@[action "issue a ticket"]
def Model.issue (model : Model) : Outcome := {
  returned := .issued ⟨model.issued + 1⟩
  announced := []
  model := { issued := model.issued + 1 }
}

@[action "tear up ticket {ticket}"]
def Model.tearUp (model : Model) (ticket : Ticket) : Outcome := {
  returned := .issued ticket
  announced := []
  model := model
}

declare_actions

structure Desk where
  latest : Option Ticket
deriving Repr, DecidableEq

@[observer]
def desk : Reglur.Observer Model Desk where
  name := "the desk"
  sees model := { latest := if model.issued == 0 then none else some ⟨model.issued⟩ }

open Reglur.Scenario

@[scenario "tickets are counted from 1"]
def counted : Scenario Unit := do
  let result ← issue
  expect result = .issued 1
  issue
  expect (← see desk).latest = some 2
  tearUp 2

declare_rulebook "tickets"

def vocabulary : Json := (Json.parse (rulebook.vocabulary.getD "")).toOption.getD Json.null

def part (json : Json) (path : List String) : String :=
  (path.foldl (fun inner name => inner.getObjValD name) json).compress

#guard part vocabulary ["types", "Desk"]
  == "{\"record\":[{\"name\":\"latest\",\"type\":{\"option\":{\"handle\":\"ticket\"}}}]}"
#guard part vocabulary ["types", "Returned"]
  == "{\"choice\":[{\"fields\":[{\"name\":\"ticket\",\"type\":{\"handle\":\"ticket\"}}],\"name\":\"issued\"}]}"

-- The title of a step shows the handle as the rules count it.
#guard rulebook.title (.tearUp 2) == some "tear up ticket 2"

end ReglurTests.Handles
