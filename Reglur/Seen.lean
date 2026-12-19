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
  /-- The action, as it was sent. Missing when several were taken together:
  then only what the observers show afterwards is known for sure. -/
  action    : Option Json
  returned  : Json
  announced : Json
  /-- What each observer showed before the step, by the name it is shown as. -/
  before    : List (String × Json)
  /-- What each observer showed after it. -/
  after     : List (String × Json)

/-- A law with its title. It answers whether the step keeps it: yes, no, or
that it has nothing to say about this step. A step it cannot read is an
error. -/
structure Law where
  title : String
  check : Seen → Except String (Option Bool)
  source : Option Name := none

def Law.ofCheck (title : String) (check : Seen → Except String (Option Bool)) : Law :=
  { title, check }

def Law.fromDeclaration (name : Name) (law : Law) : Law :=
  { law with source := some name }

end Reglur
