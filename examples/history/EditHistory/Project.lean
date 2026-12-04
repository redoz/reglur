/-!
# What is in a project

Only the parts of a project that the edit history rules need: its name, and
its parts with their names and positions.

Rust: `ProjectDocument` in `crates/smira-project/src/document.rs`. The real
document holds far more (setups, plan, profiles). None of that is described here.
-/

namespace EditHistory

/-- A part on the print bed. Positions are whole millimetres. -/
structure Part where
  id   : Nat      -- the order in which parts were created: 0, 1, 2, ...
  name : String
  x    : Int
  y    : Int
  z    : Int
deriving Repr, DecidableEq

structure Project where
  name  : String
  parts : List Part
deriving Repr, DecidableEq

/-- A part may sit at most this many millimetres from the origin, on each axis. -/
def farthest : Int := 1000000

def tooFar (v : Int) : Bool := v < -farthest || v > farthest

namespace Project

/-- A new project. -/
def empty : Project := { name := "Untitled", parts := [] }

def find (p : Project) (id : Nat) : Option Part :=
  p.parts.find? (·.id == id)

/-- The project with a newly imported part, placed at the origin.
A project that is still empty and still called "Untitled" takes the part's name. -/
def withImported (p : Project) (id : Nat) (name : String) : Project :=
  { name := if p.parts.isEmpty && p.name == "Untitled" then name else p.name,
    parts := p.parts ++ [{ id := id, name := name, x := 0, y := 0, z := 0 }] }

/-- The project with one part moved to a new position. -/
def withMoved (p : Project) (id : Nat) (x y z : Int) : Project :=
  { p with parts := p.parts.map fun part =>
      if part.id = id then { part with x := x, y := y, z := z } else part }

/-- The project with a copy of a part, placed 10 mm along x and y from the original. -/
def withCopy (p : Project) (newId : Nat) (original : Part) : Project :=
  { p with parts := p.parts ++
      [{ id := newId, name := original.name ++ " copy",
         x := original.x + 10, y := original.y + 10, z := original.z }] }

/-- The project with one part taken out. -/
def without (p : Project) (id : Nat) : Project :=
  { p with parts := p.parts.filter (·.id != id) }

end Project

end EditHistory
