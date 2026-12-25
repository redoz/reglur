import Reglur.Definition
import Reglur.Html.Book

namespace Reglur
open Lean

inductive CaseOrigin where
  | written (declaration : String)
  | generated (seed : Nat)
  | row (family : String) (parameters : Family.Parameters)
  | anonymous
deriving ToJson, FromJson, DecidableEq

structure PlannedCase (Action : Type) where
  position : Nat
  origin : CaseOrigin
  tags : List String
  script : Script Action
deriving ToJson, FromJson

def PlannedCase.code (item : PlannedCase α) : String :=
  match item.origin with
  | .generated seed => s!"Seed {seed}"
  | .row name values => Family.describe name values
  | _ => "S" ++ Reader.num item.position

inductive Mode where
  | compare
  | laws
  | both
deriving ToJson, FromJson, DecidableEq

structure Selection where
  scenarios : List String := []
  seeds : List Nat := []
  families : List String := []
  parameters : Family.Parameters := []
  tags : List String := []
  exclude : List String := []
  laws : List String := []
  mode : Option Mode := none
deriving ToJson

def Selection.hasCases (selection : Selection) : Bool :=
  !selection.scenarios.isEmpty || !selection.seeds.isEmpty || !selection.tags.isEmpty
    || !selection.exclude.isEmpty || !selection.families.isEmpty || !selection.parameters.isEmpty

structure SelectedCheck where
  position : Nat
  law : Law

def Law.key (law : Law) : Option String := do
  if let some name := law.source then
    return match law.bindingKey with
      | none => name.toString
      | some key => s!"{name}:{key}"
  let .domain observer declaration kind := law.binding
    | none
  return s!"{observer}:{declaration}:{Reader.str (toJson kind)}"

def SelectedCheck.code (c : SelectedCheck) := "C" ++ Reader.num c.position

structure Plan (Action : Type) where
  mode : Mode
  cases : List (PlannedCase Action)
  checks : List SelectedCheck

def checkSelection (laws : List Law) (keys : List String) (persistent := true)
    : Except String (List SelectedCheck) := do
  let checks := laws.zipIdx 1 |>.map fun (law, i) => SelectedCheck.mk i law
  if keys.isEmpty && !persistent then return checks
  let known := laws.filterMap Law.key
  unless known.eraseDups.length == known.length do
    throw "ambiguous check identity"
  let selects := fun (key : String) (c : SelectedCheck) =>
    c.law.key == some key || c.law.source.any (·.toString == key)
  for key in keys do
    unless checks.any (selects key) do
      throw s!"unknown check: {key}"
  return checks.filter fun c => keys.isEmpty || keys.any (selects · c)

private def Selection.includes (selection : Selection) (source : CaseOrigin) (tags : List String)
    : Bool :=
  let origin :=
    match source with
    | .written name => selection.scenarios.contains name
    | .generated seed => selection.seeds.contains seed
    | .row name values =>
      selection.families.contains name && Family.matchesParameters selection.parameters values
    | .anonymous => false
  (origin || (selection.scenarios.isEmpty && selection.seeds.isEmpty && selection.families.isEmpty))
    && (selection.tags.isEmpty || selection.tags.any tags.contains)
    && ! selection.exclude.any tags.contains

variable {Model Action Returned Announced : Type}

private def Rulebook.selectedCases
    [BEq Action]
    (book : Rulebook Model Action Returned Announced) (selection : Selection)
    (generate persistent : Bool)
    : Except String (List (PlannedCase Action)) := do
  if !selection.seeds.isEmpty && !selection.scenarios.isEmpty then
    throw "choose written scenarios or seeds"
  if selection.families.isEmpty then
    unless selection.parameters.isEmpty do
      throw "--param requires --family"
  else
    unless selection.seeds.isEmpty && selection.scenarios.isEmpty do
      throw "choose families, written scenarios or seeds"
    Family.validateSelection book.families selection.families selection.parameters
  -- A program can supply its own scripts without publishing declarations for them.
  let named := persistent || selection.hasCases
  let catalog ← if named then (← Json.parse book.catalog).getArr? else pure #[]
  let written := catalog.filter (Reader.text · "kind" == "scenario")
  let names := written.map (Reader.text · "id")
  unless names.toList.eraseDups.length == names.size do
    throw "duplicate scenario declaration"
  unless written.isEmpty
      || written.toList.map (Reader.text · "title") == book.scenarios.map Prod.fst do
    throw "scenario declarations do not match the assembled book"
  let tagsByName := if named then book.tags else []
  for name in selection.scenarios ++ tagsByName.map (·.1.toString) do
    unless names.contains name do
      throw s!"unknown scenario: {name}"
  for tag in selection.tags ++ selection.exclude do
    unless tagsByName.any (·.2.contains tag) || book.families.any (·.tags.contains tag) do
      throw s!"unknown tag: {tag}"
  for seed in selection.seeds do
    unless book.pickAction.isSome && seed < book.randomScenarios do
      throw s!"unknown seed: {seed}"
  let mut cases := []
  for ((title, recorded), i) in book.recorded.zipIdx do
    let .ok script := recorded
      | throw s!"scenario failed: {title}"
    let declaration := names[i]?
    let tags :=
      tagsByName.flatMap fun (name, tags) => if declaration == some name.toString then tags else []
    let origin := (declaration.map CaseOrigin.written).getD .anonymous
    if selection.includes origin tags then
      cases := PlannedCase.mk (i + 1) origin tags script :: cases
  if let some pick := book.pickAction.filter (fun _ => generate && selection.families.isEmpty) then
    for seed in [:book.randomScenarios] do
      if selection.includes (.generated seed) [] then
        cases :=
          ⟨book.scenarios.length + seed + 1, .generated seed, [], book.randomScript pick seed⟩
            :: cases
  unless selection.families.isEmpty do
    let mut position :=
      book.scenarios.length + (if book.pickAction.isSome then book.randomScenarios else 0)
    for family in book.families do
      let name := family.name.toString
      if selection.families.contains name then
        for ((values, scenario), i) in family.rows.zipIdx 1 do
          let origin := CaseOrigin.row name values
          unless selection.includes origin family.tags do
            continue
          let title := Family.describe name values
          let script ←
            (book.recordScenario title scenario).mapError fun failure =>
              s!"{title}, after {failure.afterSteps} steps: {failure.message}"
          cases := ⟨position + i, origin, family.tags, script⟩ :: cases
      position := position + family.rows.length
  if cases.isEmpty && selection.hasCases then throw "no cases selected"
  return cases.reverse

def Rulebook.plan
    [BEq Action]
    (book : Rulebook Model Action Returned Announced)
    (selection : Selection := {}) (persistent := true)
    : Except String (Plan Action) := do
  let mode := selection.mode.getD (if book.laws.isEmpty then .compare else .both)
  if mode == .compare && !selection.laws.isEmpty then throw "--law requires a law run"
  let checks ←
    if mode == .compare then pure [] else checkSelection book.laws selection.laws persistent
  if mode != .compare && checks.isEmpty then throw "no checks selected"
  let cases ← book.selectedCases selection true persistent
  if cases.isEmpty then throw "no cases selected"
  return ⟨mode, cases, checks⟩

/-- A search may start without any examples. Only driver search runs random cases by default. -/
def Rulebook.searchBaseline
    [BEq Action]
    (book : Rulebook Model Action Returned Announced) (selection : Selection)
    (everything driver : Bool)
    : Except String (List (PlannedCase Action)) := do
  unless selection.laws.isEmpty && selection.mode.isNone do
    throw "reach accepts only case selectors"
  if everything && selection.hasCases then throw "--everything conflicts with case selectors"
  let cases ← book.selectedCases selection (driver || !selection.seeds.isEmpty) false
  return if everything then cases.filter (·.origin matches .generated _) else cases

end Reglur
