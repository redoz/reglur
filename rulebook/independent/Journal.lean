import Reglur

namespace Journal
open Reglur.Scenario

structure Model where
  lines : List String := []
deriving DecidableEq

inductive Reply where
  | saved (index : Nat)
  | skipped
deriving DecidableEq, Repr

@[action "write {text}"]
structure WriteLine where
  text : Option String

@[handler]
def write (m : Model) (line : WriteLine) : Reglur.Outcome Model Reply Reglur.Silent :=
  match line.text with
  | none => ⟨.skipped, [], m⟩
  | some text => ⟨.saved m.lines.length, [], ⟨m.lines ++ [text]⟩⟩

@[action]
def Model.clear (_ : Model) : Reglur.Outcome Model Reply Reglur.Silent :=
  ⟨.skipped, [], {}⟩

declare_actions

structure Page where
  entries : List String
deriving Lean.FromJson

@[observer]
def page : Reglur.Observer Model Page where
  name := "current page"
  slow := true
  sees m := ⟨m.lines⟩

@[invariant "One line fits"]
def fits (p : Page) : Prop := p.entries.length ≤ 1

@[scenario "Overfill and clear"]
def edit : Scenario Unit := do
  quickly (writeLine none)
  writeLine (some "first")
  let previous ← see page
  writeLine previous.entries.head?
  expect (← returned) = Reply.saved 1
  clear

declare_rulebook "Notebook" where
  laws := laws_for% page [fits]
end Journal
