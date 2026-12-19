import Reglur

namespace Board
open Reglur.Scenario

structure Model where
  digit : Nat := 0
deriving DecidableEq

@[action]
def Model.write (_ : Model) (digit : Nat) : Reglur.Outcome Model Nat Nat :=
  ⟨digit, [digit], ⟨digit⟩⟩

@[action]
def Model.readDigit (m : Model) : Reglur.Outcome Model Nat Nat :=
  ⟨m.digit, [], m⟩

@[action]
def Model.increment (m : Model) : Reglur.Outcome Model Nat Nat :=
  ⟨m.digit, [], ⟨m.digit + 1⟩⟩

declare_actions

structure Display where
  digit : Nat
deriving Lean.FromJson

@[observer]
def screen : Reglur.Observer Model Display where
  name := "board"
  slow := true
  sees m := ⟨m.digit⟩

def race : Scenario Unit := quickly (together do
  write 4
  write 7)

@[scenario "A later read reveals the last writer"]
def delayed : Scenario Unit := do
  race
  let d := (← see screen).digit
  expect d = 4 ∨ d = 7
  readDigit
  readDigit

@[scenario "The display reveals the last writer immediately"]
def visible : Scenario Unit := do
  together do
    write 4
    write 7

@[scenario "Two identical requests receive different tickets"]
def tickets : Scenario Unit := do
  together do
    increment
    increment
  expect (← see screen).digit = 2

@[scenario "A second group starts from either previous result"]
def chained : Scenario Unit := do
  race
  together do
    increment
    readDigit

@[scenario "Reads inside the group see the board on entry"]
def entry : Scenario Unit := do
  write 2
  together do
    write 9
    expect (← see screen).digit = 2
    expect (← returned) = 2
    write (← see screen).digit

@[scenario "A dozen readers do not change the board"]
def readers : Scenario Unit := together (times 12 (readDigit : Scenario Unit))

declare_rulebook "Shared board"
end Board
