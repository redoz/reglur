import Lean

/-!
Shared results of reading a checked expression. Keep declaration identities
alongside the text so other views can relate rules without parsing prose.
-/
namespace Reglur.Reading

open Lean

def series (labels : List α) (separator : String → α) : List α :=
  match labels.reverse with
  | [] | [_] => labels
  | [second, first] => [first, separator " and ", second]
  | last :: rest => rest.reverse.intersperse (separator ", ") ++ [separator ", and ", last]

def enumerate (labels : List String) : String := String.join (series labels id)

structure StateUpdate where
  response : Name
  collection : Name
  identity : Name
  field : Name
  target : Name
deriving BEq, ToJson, Inhabited

structure StateCase where
  update : StateUpdate
  current : Name
  requested : Name
  answer : Name
  condition : String
deriving Inhabited

structure Decision where
  condition : String
  response : String
  stateCase : Option StateCase := none
deriving Inhabited

instance : ToJson Decision where
  toJson d := Json.mkObj [("condition", d.condition), ("response", d.response)]

structure Meaning where
  term : String
  declaration : Name
  preceding : String
  explanation : Option String := none
  responses : Option (List String) := none
  responseTable : List Decision := []
  update : Option StateUpdate := none
  accepted : List Name := []
deriving ToJson, Inhabited

/-- One independently sufficient condition, not a row in a priority table. -/
structure ResponseCondition where
  conditions : List String
  anyFails : Bool
  response : String
deriving ToJson, Inhabited

/-- One quantifier and its body, or an unscoped condition in the same conjunction. -/
structure ConditionGroup where
  heading : String
  lines : List String
deriving ToJson, Inhabited

structure Clause where
  when : String
  requirements : List String
  decisions : List Decision := []
  meaning : Option Meaning := none
  outcome : Option ResponseCondition := none
  groups : List ConditionGroup := []
deriving ToJson, Inhabited

abbrev Clauses := List Clause

def words (name : Name) : String :=
  name.getString!.toList.foldl
    (fun s c =>
      if c == '_' then
        s ++ " "
      else if c.isUpper && !s.isEmpty then
        (s ++ " ").push c.toLower
      else
        s.push c.toLower)
    ""

end Reglur.Reading
