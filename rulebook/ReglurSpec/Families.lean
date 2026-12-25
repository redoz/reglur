import ReglurSpec.Commands

namespace ReglurSpec.Commands

abbrev Parameters := List (String × String)

/--
A family is a finite table of scenarios. Give every family a distinct name.
Give every row the same named columns in the same order.
Each combination of values names one case in that family. Column names must be
nonblank and cannot contain `=`. Values are public identifiers, like tags.
The same values may occur in another family.
-/
@[rule "A family must have at least one row and one parameter. Parameter names and complete rows must be unique."]
def familyTable (rows : List Parameters) (valid : Bool) : Prop :=
  let names := (rows.head?.getD []).map Prod.fst
  valid
    = decide
      (names ≠ [] ∧ names.Nodup ∧ rows.Nodup
        ∧ names.all (fun n => !n.trimAscii.isEmpty && ! n.contains '=') = true
        ∧ rows.all (fun row => row.map Prod.fst == names) = true)

private def sizes : List Parameters := [
  [("size", "1"), ("colour", "red")], [("size", "2"), ("colour", "red")],
  [("size", "2"), ("colour", "blue")]
]

#guard (rules_for% [familyTable]).permits sizes true
#guard (rules_for% [familyTable]).permits (sizes ++ sizes) false
#guard (rules_for% [familyTable]).permits [[("size", "1"), ("size", "2")]] false
#guard (rules_for% [familyTable]).permits (sizes ++ [[("size", "3")]]) false

/--
Select tables explicitly with `--family NAME` in run, laws, audit or reach.
Use `--param NAME=VALUE` to narrow the selection. The first `=` separates
the name and value. Accept alternatives for one
parameter and require every requested parameter. Reject unknown names, values
and empty selections. Do not mix family selection with written cases or seeds.

Number rows after the written and random cases, in family and row order.
Keep the original position, family and parameters in plans, audits and replay.
Every row runs as a separate scenario. Apply family tags to every row.
Keep the table out of both reading editions and the default list of scenarios.
-/
@[rule "A parameter filter must retain matching rows in table order, with their original positions."]
def familyRows (input : Nat × List Parameters × Parameters) (selected : List Nat) : Prop :=
  let (first, rows, requested) := input
  selected
    = (rows.zipIdx first).filterMap fun (row, position) => do
      guard (requested.all fun (key, _) =>
        row.any fun pair => pair.1 == key && requested.contains pair)
      return position

#guard (rules_for% [familyRows]).permits
  (8, sizes, [("size", "2"), ("colour", "blue"), ("colour", "red")]) [9, 10]
#guard (rules_for% [familyRows]).permits (8, sizes, [("size", "1"), ("colour", "blue")]) []

end ReglurSpec.Commands
