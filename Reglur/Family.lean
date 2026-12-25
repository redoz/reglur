import Lean.Data.Json
import Std.Data.HashSet

namespace Reglur

/-- A finite table of scenarios, identified by public parameter values. -/
structure Family (Scenario : Type) where
  name : Lean.Name
  rows : List (List (String × String) × Scenario)
  tags : List String := []

namespace Family

abbrev Parameters := List (String × String)

def describe (name : String) (values : Parameters) : String :=
  let pairs := values.map fun (key, value) => s!"{key}={value}"
  s!"{name} ({String.intercalate ", " pairs})"

def validate (family : Family α) : Except String Unit := do
  let (first, _) :: _ := family.rows
    | throw s!"empty family: {family.name}"
  let keys := first.map Prod.fst
  if keys.isEmpty || keys.any (fun key => key.trimAscii.isEmpty || key.contains '=')
      || keys.eraseDups != keys then
    throw s!"invalid parameters for family {family.name}"
  let mut seen : Std.HashSet Parameters := {}
  for (values, _) in family.rows do
    unless values.map Prod.fst == keys do
      throw s!"inconsistent parameters for family {family.name}"
    if seen.contains values then throw s!"duplicate row: {describe family.name.toString values}"
    seen := seen.insert values

def matchesParameters (filters row : Parameters) : Bool :=
  filters.all fun (key, _) => row.any fun pair => pair.1 == key && filters.contains pair

def validateSelection (families : List (Family α)) (names : List String) (filters : Parameters)
    : Except String Unit := do
  let known := families.map (·.name.toString)
  if families.any (·.name.isAnonymous) || known.eraseDups != known then
    throw "family names must be distinct and nonempty"
  for name in names do
    unless known.contains name do
      throw s!"unknown family: {name}"
  let chosen := families.filter fun family => names.contains family.name.toString
  chosen.forM validate
  for (key, value) in filters do
    unless chosen.any (fun family => family.rows.any fun (row, _) => row.contains (key, value)) do
      throw s!"unknown family parameter: {key}={value}"

end Family
end Reglur
