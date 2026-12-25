import Reglur.Replay
import Reglur.Report
import Reglur.Audit.External

namespace Reglur.Audit
open Lean Reader

structure Policy where
  requireSpecific : Bool := false
  requireGroup : Bool := false
  requireDriver : List String := []
  requireEvidence : List String := []
  privateFields : List String := []
deriving ToJson

partial def Policy.publish (policy : Policy) (value : Json) : Json :=
  if policy.privateFields.isEmpty then
    value
  else
    match value with
    | .arr items => .arr (items.map policy.publish)
    | .obj fields =>
      Json.mkObj (fields.toList.filterMap fun (key, item) =>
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

structure Tally where
  total : Nat := 0
  kept : Nat := 0
  readable : Nat := 0
deriving ToJson

def Tally.add (a b : Tally) : Tally := ⟨a.total + b.total, a.kept + b.kept, a.readable + b.readable⟩

def Tally.record (a : Tally) (result : CheckResult) : Tally :=
  a.add ⟨1, if result == .kept then 1 else 0, if result.readable then 1 else 0⟩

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
  evaluations : Tally
deriving ToJson

def Requirement.evaluated (item : Requirement) : Bool := item.evaluations.readable > 0

def Requirement.gap (item : Requirement) : Bool := item.inspections == 0 && !item.evaluated

def Policy.validate (policy : Policy) (book : Book) : Except String Unit := do
  for name in policy.requireDriver ++ policy.requireEvidence do
    unless name == "*" || book.requirements.any (text · "id" == name) do
      throw s!"unknown requirement: {name}"

def Policy.missing (policy : Policy) (item : Requirement) : Option String := do
  let includes := fun (names : List String) => names.contains "*" || names.contains item.id
  if includes policy.requireDriver && !item.evaluated then
    return s!"{item.id}: no readable driver result"
  guard (includes policy.requireEvidence && item.gap)
  return s!"{item.id}: no output inspection or readable driver result"

def coverage (rows : Array Requirement) : List Name × List Name :=
  let names := fun (test : Requirement → Bool) => (rows.toList.filter test).map (·.id.toName)
  (names (·.inspections > 0), names (·.evaluated))

def lost (baseline current : List Name × List Name) :=
  (baseline.1.removeAll current.1, baseline.2.removeAll current.2)

def summary (rows : Array Requirement) : String :=
  let (inspected, evaluated) := coverage rows
  s!"{rows.size} requirements: {inspected.length} inspected, {evaluated.length} checked on driver \
      replies, "
    ++ s!"{(rows.filter (·.gap)).size} without recorded implementation evidence"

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
  evaluations : Tally := {}
deriving ToJson

def CheckScope.description (scope : CheckScope) : String :=
  if scope.selected.isNone then
    "Not selected"
  else if scope.unvisited > 0 then
    s!"Partial · {scope.unvisited} steps not visited"
  else if scope.visited == 0 then
    "No business steps"
  else if scope.evaluations.total == 0 then
    "Never applicable"
  else
    s!"{scope.visited} steps visited · {scope.inapplicable} inapplicable"

structure Report where
  requirements : Array Requirement
  checks : Array CheckScope
  attempts : Nat
  problems : Nat
  failed : Bool
  external : Option External := none

def Report.status (report : Report) : UInt32 :=
  if report.failed then
    1
  else if report.problems > 0 then
    2
  else
    0

def Report.exitCode (report : Report) : UInt32 :=
  let statuses := [report.status, (report.external.map External.status).getD 0]
  if statuses.contains 1 then
    1
  else if statuses.contains 2 then
    2
  else
    0

private def inventory (book : Book) (inspections : Std.HashMap Name Nat) (checks : Array CheckScope)
    : Except String (Array Requirement) := do
  let ids := book.requirements.map (text · "id")
  unless ids.toList.eraseDups.length == ids.size do
    throw "duplicate requirement identity"
  for name in inspections.keys do
    unless ids.contains name.toString do
      throw s!"inspection outside the book: {name}"
  let mut model : Std.HashMap String (Array ModelEvaluation) := {}
  for (story, i) in (entries book.data "examples").zipIdx 1 do
    for (step, j) in (entries story "steps").zipIdx 1 do
      for check in entries step "modelChecks" do
        let index ← check.getObjValAs? Nat "index"
        let some source := checks[index]?
          | throw "unknown model check"
        let some id := source.requirement
          | continue
        let result : ModelEvaluation := {
          scenario := "S" ++ num i
          step := j
          action :=
            (← step.getObjValAs? String "text")
              ++ (if (field step "writtenOrder").isNull then
                    ""
                  else
                    " (model replay in written order)")
          check := source.code
          result := ← check.getObjValAs? _ "status"
        }
        model := model.insert id ((model.getD id #[]).push result)
  let related := fun kind id =>
    (book.items kind).filterMap fun entry => do
      guard ((entries entry "targets").contains (.str id))
      return book.code entry
  book.requirements.mapM fun requirement => do
    let id ← requirement.getObjValAs? String "id"
    let owner := field requirement "chapter"
    let some sectionInfo := book.chapters.find? (field · "id" == owner)
      | throw s!"unknown chapter: {id}"
    let modelResults := model.getD id #[]
    let bound := checks.filter (·.requirement == some id)
    return {
      id
      code := book.code requirement
      title := text requirement "title"
      chapterTitle := text sectionInfo "title"
      illustrations := related "scenario" id
      proofs := related "proof" id
      selections := bound.map (·.code)
      modelChecks := modelResults.size
      modelResults
      inspections := inspections.getD id.toName 0
      evaluations := bound.foldl (fun tally scope => tally.add scope.evaluations) {}
    }

private def publishedStep
    (policy : Policy) (event : StepObservation) (checks : Array SelectedCheck) (laws : Bool)
    : Json := Id.run do
  let seen := event.seen
  let requested := seen.action.getD (toJson seen.group)
  let views := fun (items : List (String × Json)) => policy.publish (Json.mkObj items)
  let findings :=
    event.checks.results.map fun (i, result) =>
      Json.mkObj [("check", toJson (checks[i]?.map SelectedCheck.code)), ("result", toJson result)]
  let skipped :=
    if laws && !event.setup then (checks.extract event.checks.visited).map (·.code) else #[]
  let prediction :=
    event.prediction.map fun p =>
      Json.mkObj [
        ("returned", policy.publish p.returned), ("announced", policy.publish p.announced),
        ("sightings", views p.sightings)
      ]
  return Json.mkObj [
    ("step", toJson event.step), ("setup", toJson event.setup),
    ("request", policy.publish requested),
    ("together", toJson seen.action.isNone), ("observers", toJson event.observers),
    ("beforeOrigin", if event.step == 1 then .str "initial model" else .str "preceding SUT report"),
    ("before", views seen.before), ("after", views seen.after),
    ("returned", policy.publish seen.returned), ("announced", policy.publish seen.announced),
    ("prediction", toJson prediction), ("compatibleFutures", toJson event.compatibleFutures),
    ("results", toJson findings), ("unvisited", toJson skipped)
  ]

def scopes (book : Rulebook M A R N) (plan : Plan A) : Array CheckScope :=
  let selected := plan.checks.toArray
  let planned :=
    (plan.cases.map fun item =>
      item.script.steps.countP fun step => ! step.actions.any book.isFixture).sum
  book.laws.toArray.zipIdx.map fun (law, i) =>
    let position := (selected.findIdx? (·.position == i + 1)).map (· + 1)
    {
      code := "C" ++ num (i + 1)
      title := law.title
      key := law.key
      binding := law.binding
      requirement := law.source.map Name.toString
      selected := position
      unvisited := if position.isSome then planned else 0
      : CheckScope
    }

structure AttemptReport where
  attempt : Json
  checks : Array CheckScope
  evaluations : Array (Array Evaluation)
  problems : Array String

def describeAttempt
    (book : Rulebook M A R N) (policy : Policy) (selected : Array SelectedCheck)
    (prior : Array CheckScope) (mode : Mode) (item : PlannedCase A) (attempt : Attempt)
    [ToJson A]
    : Except String AttemptReport := do
  let laws := mode == .laws
  let privateData := !policy.privateFields.isEmpty
  let steps := item.script.steps.toArray
  if attempt.ending matches .passed then
    unless attempt.observations.size == steps.size do
      throw "missing observations for completed case"
  let mut checks := prior
  let mut evaluations := Array.replicate prior.size #[]
  let mut observations := #[]
  let mut problems := #[]
  for (event, i) in attempt.observations.zipIdx do
    let some step := steps[i]?
      | throw "unexpected step"
    unless event.run == attempt.run && event.step == i + 1
        && event.checks.visited <= selected.size do
      throw "invalid observation reference"
    let observation :=
      (publishedStep policy event selected laws).setObjVal! "thorough" (toJson step.thorough)
    if !laws || event.setup then
      observations := observations.push observation
      continue
    let action := if privateData then "Recorded step" else book.describeStep step
    let mut findings := event.checks.results.toList
    let mut specific := false
    let mut groupChecks := #[]
    for j in [:event.checks.visited] do
      let some check := selected[j]?
        | throw "missing selected check"
      let k := check.position - 1
      unless k < checks.size do
        throw "missing original check"
      checks :=
        checks.modify k fun c => { c with visited := c.visited + 1, unvisited := c.unvisited - 1 }
      if findings.head?.map Prod.fst != some j then
        checks := checks.modify k fun c => { c with inapplicable := c.inapplicable + 1 }
        continue
      let (_, result) :: rest := findings
        | throw "missing result"
      findings := rest
      specific := specific || (check.law.binding == .action && result.readable)
      if check.law.binding == .group && result.readable then
        groupChecks := groupChecks.push check.code
      let evaluation : Evaluation := {
        scenario := item.code
        run := attempt.run
        step := event.step
        check := check.code
        result
        action
        expected := field (field observation "prediction") "returned"
        predicted := event.prediction.isSome
        actual := field observation "returned"
        responsesMatch := event.prediction.any fun p => sameJson p.returned event.seen.returned
      }
      evaluations := evaluations.modify k (·.push evaluation)
      checks := checks.modify k fun c => { c with evaluations := c.evaluations.record result }
    unless findings.isEmpty do
      throw "result outside the visited selection"
    if step.isTogether then
      observations := observations.push (observation.setObjVal! "groupChecks" (toJson groupChecks))
      if policy.requireGroup && groupChecks.isEmpty then
        problems := problems.push s!"{attempt.run}, step {event.step}: no readable group check"
    else
      observations := observations.push observation
      if policy.requireSpecific && !specific then
        problems :=
          problems.push s!"{attempt.run}, step {event.step}: no readable action-specific check"
  let outcome :=
    match attempt.ending with
    | .passed => "completed"
    | .failed _ => "mismatch"
    | .broken _ => "violation"
    | .cutShort _ => "interrupted"
  if let .cutShort c := attempt.ending then
    let why := if privateData then "driver interrupted" else c.why
    problems := problems.push s!"{attempt.run}, step {c.step}: {why}"
  let detail := if privateData then Json.null else toJson attempt.ending
  let entry :=
    Json.mkObj [
      ("run", attempt.run), ("scenario", item.code), ("mode", toJson mode),
      ("script", digest (toJson item.script.steps)),
      ("position", toJson item.position), ("origin", toJson item.origin),
      ("observations", .arr observations), ("outcome", outcome), ("detail", detail),
      ("unobservedSteps", toJson (steps.size - observations.size))
    ]
  return ⟨entry, checks, evaluations, problems⟩

def notStarted (item : PlannedCase A) (mode : Mode) (reason : Option String) : Json :=
  Json.mkObj [
    ("run", .null), ("scenario", item.code), ("mode", toJson mode),
    ("position", toJson item.position), ("origin", toJson item.origin),
    ("observations", .arr #[]), ("outcome", "not started"), ("detail", toJson reason),
    ("unobservedSteps", toJson item.script.steps.length)
  ]

def report
    (index : Book) (inspections : Std.HashMap Name Nat) (checks : Array CheckScope)
    (attempts problems : Nat) (failed : Bool)
    : Except String Report := do
  let rows ← inventory index inspections checks
  return { requirements := rows, checks, attempts, problems, failed }

end Reglur.Audit
