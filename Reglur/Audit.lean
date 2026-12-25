import Reglur.Replay
import Reglur.Report

namespace Reglur.Audit
open Lean Reader

structure Policy where
  requireSpecific : Bool := false
  privateFields : List String := []
deriving ToJson

partial def Policy.publish (policy : Policy) (value : Json) : Json :=
  if policy.privateFields.isEmpty then value else
  match value with
  | .arr items => .arr (items.map policy.publish)
  | .obj fields => Json.mkObj (fields.toList.filterMap fun (key, item) =>
    if policy.privateFields.contains key then none else some (key, policy.publish item))
  | other => other

structure ModelEvaluation where
  scenario : String
  step : Nat
  action : String
  check : String
  result : CheckResult
deriving ToJson

structure Evaluation where
  scenario : String
  action : String
  run : String
  step : Nat
  check : String
  expected : Json
  actual : Json
  result : CheckResult
  predicted : Bool
  responsesMatch : Bool
deriving ToJson, FromJson

structure Requirement where
  id : String
  code : String
  chapterTitle : String
  title : String
  illustrations : Array String
  proofs : Array String
  selections : Array String
  modelChecks : Nat
  modelResults : Array ModelEvaluation
  inspections : Nat
  evaluations : Array Evaluation
deriving ToJson

def Requirement.evaluated (item : Requirement) : Bool :=
  item.evaluations.any (·.result.readable)

def Requirement.gap (item : Requirement) : Bool :=
  item.inspections == 0 && !item.evaluated

def coverage (rows : Array Requirement) : List Name × List Name :=
  let names := fun (test : Requirement → Bool) =>
    (rows.toList.filter test).map (·.id.toName)
  (names (·.inspections > 0), names (·.evaluated))

def lost (baseline current : List Name × List Name) :=
  (baseline.1.removeAll current.1, baseline.2.removeAll current.2)

def summary (rows : Array Requirement) : String :=
  let (inspected, evaluated) := coverage rows
  s!"{rows.size} requirements: {inspected.length} inspected, {evaluated.length} checked on driver replies, " ++
  s!"{(rows.filter (·.gap)).size} without recorded implementation evidence"

structure CheckScope where
  code : String
  title : String
  requirement : Option String
  key : Option String
  binding : Binding
  selected : Option Nat
  visited : Nat := 0
  inapplicable : Nat := 0
  unvisited : Nat := 0
  evaluations : Array Evaluation := #[]
deriving ToJson

def CheckScope.description (scope : CheckScope) : String :=
  if scope.selected.isNone then "Not selected"
  else if scope.unvisited > 0 then s!"Partial · {scope.unvisited} steps not visited"
  else if scope.visited == 0 then "No business steps"
  else if scope.evaluations.isEmpty then "Never applicable"
  else s!"{scope.visited} steps visited · {scope.inapplicable} inapplicable"

structure Report where
  requirements : Array Requirement
  checks : Array CheckScope
  attempts : Array Json
  problems : Array String
  status : UInt32

private def inventory (book : Book) (inspections : Std.HashMap Name Nat) (checks : Array CheckScope) :
    Except String (Array Requirement) := do
  let ids := book.requirements.map (text · "id")
  unless ids.toList.eraseDups.length == ids.size do throw "duplicate requirement identity"
  for name in inspections.keys do
    unless ids.contains name.toString do throw s!"inspection outside the book: {name}"
  let mut model : Std.HashMap String (Array ModelEvaluation) := {}
  for (story, i) in (entries book.data "examples").zipIdx 1 do
    for (step, j) in (entries story "steps").zipIdx 1 do
      for check in entries step "modelChecks" do
        let index ← check.getObjValAs? Nat "index"
        let some source := checks[index]? | throw "unknown model check"
        let some id := source.requirement | continue
        let result : ModelEvaluation := {
          scenario := "S" ++ num i, step := j, action := ← step.getObjValAs? String "text"
          check := source.code, result := ← check.getObjValAs? _ "status" }
        model := model.insert id ((model.getD id #[]).push result)
  let related := fun kind id => (book.items kind).filterMap fun entry => do
    guard ((entries entry "targets").contains (.str id))
    return book.code entry
  book.requirements.mapM fun requirement => do
    let id ← requirement.getObjValAs? String "id"
    let owner := field requirement "chapter"
    let some sectionInfo := book.chapters.find? (field · "id" == owner) | throw s!"unknown chapter: {id}"
    let modelResults := model.getD id #[]
    let bound := checks.filter (·.requirement == some id)
    return {
      id, code := book.code requirement, title := text requirement "title"
      chapterTitle := text sectionInfo "title", illustrations := related "scenario" id
      proofs := related "proof" id, selections := bound.map (·.code)
      modelChecks := modelResults.size, modelResults, inspections := inspections.getD id.toName 0
      evaluations := bound.flatMap (·.evaluations) }

private def publishedStep (policy : Policy) (event : StepObservation) (checks : Array SelectedCheck)
    (laws : Bool) : Json := Id.run do
  let seen := event.seen
  let requested := seen.action.getD (toJson seen.group)
  let views := fun (items : List (String × Json)) => policy.publish (Json.mkObj items)
  let findings := event.checks.results.map fun (i, result) =>
    Json.mkObj [("check", toJson (checks[i]?.map SelectedCheck.code)), ("result", toJson result)]
  let skipped := if laws && !event.setup then (checks.extract event.checks.visited).map (·.code) else #[]
  let prediction := event.prediction.map fun p => Json.mkObj [
    ("returned", policy.publish p.returned), ("announced", policy.publish p.announced),
    ("sightings", views p.sightings)]
  return Json.mkObj [
    ("step", toJson event.step), ("setup", toJson event.setup), ("request", policy.publish requested),
    ("together", toJson seen.action.isNone), ("observers", toJson event.observers),
    ("beforeOrigin", if event.step == 1 then .str "initial model" else .str "preceding SUT report"),
    ("before", views seen.before), ("after", views seen.after),
    ("returned", policy.publish seen.returned), ("announced", policy.publish seen.announced),
    ("prediction", toJson prediction), ("compatibleFutures", toJson event.compatibleFutures),
    ("results", toJson findings), ("unvisited", toJson skipped)]

def report (book : Rulebook M A R N) (index : Book) (plan : Plan A) (passes : List Pass)
    (inspections : Std.HashMap Name Nat := {}) (policy : Policy := {}) [ToJson A]
    (model : List ModelChecks := []) :
    Except String Report := do
  let selected := plan.checks.toArray
  let planned := (plan.cases.map fun item =>
    item.script.steps.countP fun step => !step.actions.any book.isFixture).sum
  let mut scopes := book.laws.toArray.zipIdx.map fun (law, i) =>
    let position := (selected.findIdx? (·.position == i+1)).map (·+1)
    { code := "C" ++ num (i+1), title := law.title, key := law.key, binding := law.binding,
      requirement := law.source.map Name.toString,
      selected := position, unvisited := if position.isSome then planned else 0 : CheckScope }
  let mut attempts := #[]
  let mut problems := #[]
  let mut failed := model.any (·.broken)
  let privateData := !policy.privateFields.isEmpty
  for item in plan.cases, result in model do
    if let some reason := result.problem then
      let diagnosis := if privateData then "details withheld" else reason
      problems := problems.push s!"{item.code}, model: {diagnosis}"
  for pass in passes do
    let laws := pass.mode == .laws
    let results := pass.results
    failed := failed || results.exitCode == 1
    for reason in results.problems do problems := problems.push (if privateData then "Driver error" else reason)
    if results.notRun > 0 then
      let why := if privateData then "execution stopped" else results.stopped.getD "unknown reason"
      problems := problems.push s!"{results.notRun} cases not started: {why}"
    unless pass.attempts.size + results.notRun == plan.cases.length do throw "missing case outcome"
    for item in plan.cases, attempt in pass.attempts do
      let steps := item.script.steps.toArray
      if attempt.ending matches .passed then
        unless attempt.observations.size == steps.size do throw "missing observations for completed case"
      let mut observations := #[]
      for (event, i) in attempt.observations.zipIdx do
        let some step := steps[i]? | throw "unexpected step"
        unless event.run == attempt.run && event.step == i + 1 && event.checks.visited <= selected.size do
          throw "invalid observation reference"
        let observation := (publishedStep policy event selected laws).setObjVal! "thorough" (toJson step.thorough)
        observations := observations.push observation
        if !laws || event.setup then continue
        let action := if privateData then "Recorded step" else book.describeStep step
        let mut findings := event.checks.results.toList
        let mut specific := false
        for j in [:event.checks.visited] do
          let some check := selected[j]? | throw "missing selected check"
          let k := check.position - 1
          unless k < scopes.size do throw "missing original check"
          scopes := scopes.modify k fun prior =>
            { prior with visited := prior.visited + 1, unvisited := prior.unvisited - 1 }
          if findings.head?.map Prod.fst != some j then
            scopes := scopes.modify k fun prior => { prior with inapplicable := prior.inapplicable + 1 }
            continue
          let (_, result) :: rest := findings | throw "missing result"
          findings := rest
          specific := specific || (check.law.binding == .action && result.readable)
          let evaluation : Evaluation := {
            scenario := item.code, run := attempt.run, step := event.step, check := check.code, result, action
            expected := field (field observation "prediction") "returned"
            predicted := event.prediction.isSome, actual := field observation "returned"
            responsesMatch := event.prediction.any fun p => sameJson p.returned event.seen.returned }
          scopes := scopes.modify k fun prior =>
            { prior with evaluations := prior.evaluations.push evaluation }
        unless findings.isEmpty do throw "result outside the visited selection"
        if policy.requireSpecific && !step.isTogether && !specific then
          problems := problems.push s!"{attempt.run}, step {event.step}: no readable action-specific check"
      let outcome := match attempt.ending with
        | .passed => "completed"
        | .failed _ => "mismatch"
        | .broken _ => "violation"
        | .cutShort _ => "interrupted"
      if let .cutShort c := attempt.ending then
        let why := if privateData then "driver interrupted" else c.why
        problems := problems.push s!"{attempt.run}, step {c.step}: {why}"
      let detail := if privateData then Json.null else toJson attempt.ending
      attempts := attempts.push (Json.mkObj [
        ("run", attempt.run), ("scenario", item.code), ("mode", toJson pass.mode),
        ("script", digest (toJson item.script.steps)),
        ("position", toJson item.position), ("origin", toJson item.origin),
        ("observations", .arr observations), ("outcome", outcome), ("detail", detail),
        ("unobservedSteps", toJson (steps.size - observations.size))])
    for item in plan.cases.drop pass.attempts.size do
      attempts := attempts.push (Json.mkObj [
        ("run", .null), ("scenario", item.code), ("mode", toJson pass.mode),
        ("position", toJson item.position), ("origin", toJson item.origin),
        ("observations", .arr #[]), ("outcome", "not started"),
        ("detail", if privateData then .null else toJson results.stopped),
        ("unobservedSteps", toJson item.script.steps.length)])
  for scope in scopes do
    if scope.selected.isSome && !scope.evaluations.any (·.result.readable) then
      problems := problems.push s!"{scope.code}: no readable result. {scope.description}."
  let rows ← inventory index inspections scopes
  return ⟨rows, scopes, attempts, problems, if failed then 1 else if problems.isEmpty then 0 else 2⟩

end Reglur.Audit
