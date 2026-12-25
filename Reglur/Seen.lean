import Lean.Data.Json

/-!
# A step, as seen from outside

A law about behavior should not depend on how the rules work out their
answers. It should be a statement about what anyone can see: the action that
was taken, what it handed back and announced, and what the observers showed
before and after.

This is one step in that form, as plain JSON: what was sent to the system
under test (SUT) and what it answered. A rulebook turns it into its own types
and states its laws over those; see the appointments example.

A law seen this way can be held against the SUT itself, at every step of every
run, with no model saying what the right answer is.
-/

namespace Reglur

open Lean

/-- One step, as seen from outside. -/
structure Seen where
  /--
  The action, as it was sent. Missing when several were taken together:
  then only what the observers show afterwards is known for sure.
  -/
  action : Option Json
  returned : Json
  announced : Json
  /-- What each observer showed before the step, by the name it is shown as. -/
  before : List (String × Json)
  /-- What each observer showed after it. -/
  after : List (String × Json)
  /-- Inputs of a simultaneous step, in the same order as its responses. -/
  group : List Json := []
deriving ToJson

inductive ObligationKind where
  | key
  | perSource
  | perTarget
  | lifecycle
deriving DecidableEq, ToJson

inductive Binding where
  | general
  | action
  | group
  | observer (name : Name) (transition : Bool)
  | domain (observer declaration : Name) (kind : ObligationKind)
deriving DecidableEq, ToJson

/--
A law with its title. It answers whether the step keeps it: yes, no, or
that it has nothing to say about this step. A step it cannot read is an
error.
-/
structure Law where
  title : String
  check : Seen → Except String (Option Bool)
  source : Option Name := none
  binding : Binding := .general
  bindingKey : Option Name := none

def Law.ofCheck (title : String) (check : Seen → Except String (Option Bool)) : Law := {
  title,
  check
}

def Law.fromDeclaration (name : Name) (law : Law) : Law := { law with source := some name }

/-- Distinguish several uses of a requirement, e.g. on two views of the same ledger. -/
def Law.bindAs (key : Name) (law : Law) : Law := { law with bindingKey := some key }

def Law.forAction (law : Law) : Law := { law with binding := .action }

def Law.forGroup (law : Law) : Law := { law with binding := .group }

def Law.forObserver (observer : Name) (transition : Bool) (law : Law) : Law := {
  law with
  binding := .observer observer transition
}

def Law.forDomain
    (observer declaration : Name) (perSource : Option Bool) (transition : Bool) (law : Law)
    : Law :=
  let kind :=
    match perSource with
    | some true => ObligationKind.perSource
    | some false => .perTarget
    | none => if transition then .lifecycle else .key
  { law with binding := .domain observer declaration kind }

end Reglur
