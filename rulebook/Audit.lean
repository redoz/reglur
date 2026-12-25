import ReglurSpec

/-! Record what the self-rulebook inspected and what its driver actually reported. -/

open Lean ReglurSpec Reglur.Reader

namespace Audit

structure ModelEvaluation where
  scenario : String
  step : Nat
  action : String
  check : String
  result : Reglur.CheckResult
deriving ToJson

structure Evaluation where
  scenario : String
  action : String
  run : String
  step : Nat
  check : String
  expected : Json
  actual : Json
  result : Reglur.CheckResult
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
  item.evaluations.any fun e => e.result == .kept || e.result == .broken

def Requirement.gap (item : Requirement) : Bool :=
  item.inspections == 0 && !item.evaluated

private def finding : Reglur.CheckResult → Evidence.Finding
  | .kept => .kept
  | .broken => .broken
  | .unreadable => .unreadable
  | .incomplete => .incomplete

private def Evaluation.trace (e : Evaluation) : Evidence.Trace :=
  ⟨e.run, e.scenario, e.step, e.check, e.expected.compress, e.actual.compress, finding e.result⟩

private def evaluation (examples : Array Json) (event : Reglur.DriverEvaluation) :
    Except String Evaluation := do
  if event.scenario == 0 || event.step == 0 || event.selection == 0 then throw "invalid driver position"
  let some story := examples[event.scenario - 1]? | throw "missing written scenario"
  let some step := (entries story "steps")[event.step - 1]? | throw "missing written step"
  return {
    scenario := "S" ++ num event.scenario
    action := ← step.getObjValAs? String "text"
    run := event.run
    step := event.step
    check := "C" ++ num event.selection
    expected := ← step.getObjVal? "response"
    actual := event.returned
    result := event.result
  }

private def verifyResults (data report : Json) (events : Array Reglur.DriverEvaluation) : Except String Unit := do
  let examples := entries data "examples"
  let mut remaining := events.toList
  for row in entries report "requirements" do
    let id ← row.getObjValAs? String "id"
    let (observed, others) := remaining.partition fun e =>
      (rulebook.laws[e.selection - 1]?.bind (·.source)) == some id.toName
    remaining := others
    let saved ← row.getObjValAs? (List Evaluation) "evaluations"
    unless observed.length == saved.length do throw s!"incorrect number of driver results for {id}"
    for event in observed, result in saved do
      let some story := examples[event.scenario - 1]? | throw "missing written scenario"
      let some step := (entries story "steps")[event.step - 1]? | throw "missing written step"
      let expected : Evidence.Trace := ⟨event.run, s!"S{num event.scenario}", event.step,
        s!"C{num event.selection}", (field step "response").compress, event.returned.compress, finding event.result⟩
      unless (rules_for% [Evidence.trace]).permits expected result.trace do
        throw s!"incorrect driver result for {id} in {event.run}"
  unless remaining.isEmpty do throw "the audit omitted a driver result"

def inventory (book : Book) (inspections : Inspections) (events : Array Reglur.DriverEvaluation) :
    Except String (Array Requirement) := do
  let examples := entries book.data "examples"
  let selections := entries book.data "checkSources"
  let ids := book.requirements.map (text · "id")
  for name in inspections.keys do
    unless ids.contains name.toString do throw s!"inspection outside the book: {name}"
  for source in selections do
    unless ids.contains (str source) do throw s!"unidentified driver check: {source}"
  let mut observed : Std.HashMap String (Array Evaluation) := {}
  for event in events do
    let some source := selections[event.selection - 1]? | throw "unknown driver check"
    let id := str source
    let result ← evaluation examples event
    observed := observed.insert id ((observed.getD id #[]).push result)
  let mut model : Std.HashMap String (Array ModelEvaluation) := {}
  for (story, i) in examples.zipIdx 1 do
    for (step, j) in (entries story "steps").zipIdx 1 do
      for check in entries step "modelChecks" do
        let index ← check.getObjValAs? Nat "index"
        let some source := selections[index]? | throw "unknown model check"
        let id := str source
        let result : ModelEvaluation := {
          scenario := "S" ++ num i, step := j, action := ← step.getObjValAs? String "text"
          check := "C" ++ num (index + 1), result := ← check.getObjValAs? _ "status" }
        model := model.insert id ((model.getD id #[]).push result)
  let related := fun kind id => (book.items kind).filterMap fun entry => do
    guard ((entries entry "targets").contains (.str id))
    return book.code entry
  let mut rows := #[]
  for requirement in book.requirements do
    let id ← requirement.getObjValAs? String "id"
    let owner := field requirement "chapter"
    let some sectionInfo := book.chapters.find? (field · "id" == owner) | throw s!"unknown chapter: {id}"
    let modelResults := model.getD id #[]
    let row : Requirement := {
      id
      code := book.code requirement
      title := text requirement "title"
      chapterTitle := text sectionInfo "title"
      illustrations := related "scenario" id
      proofs := related "proof" id
      selections := selections.zipIdx.filterMap fun (source, i) =>
        if source == .str id then some ("C" ++ num (i + 1)) else none
      modelChecks := modelResults.size
      modelResults
      inspections := inspections.getD id.toName 0
      evaluations := observed.getD id #[]
    }
    let findings := Evidence.Observations.mk row.inspections
      (row.evaluations.toList.map fun e => finding e.result)
    unless (rules_for% [Evidence.implementationEvidence]).permits findings
        (row.inspections > 0, row.evaluated) do throw s!"incorrect classification: {id}"
    rows := rows.push row
  let listed := rows.toList.map (·.id.toName)
  let declared := (entries book.data "catalog").filter fun entry =>
    ["rule", "invariant", "transition"].contains (text entry "kind")
  unless declared.size == rows.size &&
      (rules_for% [Evidence.inventory]).permits (ids.toList.map String.toName) listed do
    throw "the inventory lost or repeated a requirement"
  return rows

def coverage (rows : Array Requirement) : Evidence.Coverage :=
  let names := fun (test : Requirement → Bool) =>
    (rows.toList.filter test).map (·.id.toName)
  (names (·.inspections > 0), names (·.evaluated))

-- A change to this list should explain which conformance check moved or retired.
private def baseline : Evidence.Coverage := (
  [``Authoring.knownRequirements, ``Authoring.knownChapters, ``Authoring.namedInputs,
   ``Composition.ownership, ``Evidence.conclusion, ``Evidence.illustration,
   ``Evidence.selection, ``Evidence.missingLinks,
   ``Publication.readingLayers, ``Publication.actionMap, ``Publication.capabilities, ``Publication.sourceLink,
   ``Publication.printEdition, ``Publication.leanSource, ``Publication.itemNumbers,
   ``Publication.sourceLines, ``Publication.domainSource, ``Publication.typePreview, ``Publication.examples,
   ``Publication.stepNumbers, ``Publication.stepReferences, ``Publication.occurrences,
   ``Publication.vocabulary, ``Publication.visibleNote,
   ``Publication.pdfLink, ``Publication.domainNotes, ``Publication.conceptMap, ``Publication.domainViews,
   ``Publication.associationEnds, ``Publication.runDiagram, ``Publication.transitionProofs,
   ``Publication.English.priority, ``Publication.English.concise,
   ``Protocol.Vocabulary.definitions, ``Protocol.Vocabulary.interfaceShape, ``Protocol.Vocabulary.header,
   ``Recording.expectations, ``Recording.separateSetup, ``Recording.scriptTitles,
   ``Recording.completeRequests, ``Recording.oneScript, ``Recording.correspondence],
  [``Validation.entityNames, ``Validation.identityField, ``Validation.Relationships.relationshipNames,
   ``Validation.Relationships.endpoints, ``Validation.Relationships.bounds, ``Validation.accept,
   ``Decisions.ambiguous, ``Decisions.inclusion, ``Decisions.omission, ``Decisions.conflict,
   ``Commands.htmlEdition, ``Commands.typstEdition, ``Commands.matchesTotal,
   ``Commands.differsFromTotal, ``Commands.nondecreasing, ``Commands.decreased])

private def checkBaseline (current : Evidence.Coverage) : Except String Unit := do
  let lost := (baseline.1.removeAll current.1, baseline.2.removeAll current.2)
  unless (rules_for% [Evidence.lostEvidence]).permits (baseline, current) lost do
    throw "incorrect comparison with the conformance baseline"
  unless lost == ([], []) do
    throw s!"Lost inspections: {lost.1}. Lost driver checks: {lost.2}."

#guard (checkBaseline baseline).isOk
#guard !(checkBaseline (baseline.1.tail, baseline.2)).isOk
#guard !(checkBaseline (baseline.1, baseline.2.tail)).isOk

def summary (rows : Array Requirement) : String :=
  let (inspected, evaluated) := coverage rows
  s!"{rows.size} requirements: {inspected.length} inspected, {evaluated.length} checked on driver replies, " ++
  s!"{(rows.filter (·.gap)).size} without recorded implementation evidence"

private def stepLink (scenario : String) (step : Nat) (action : String) : Html :=
  let number := ((scenario.drop 1).dropWhile (· == '0')).toString
  html%{<a href={s!"index.html#step-{number}-{step}"}>{serial scenario}<span>Step {toString step}: {action}</span></a>}

private def outcome (check : String) (result : Reglur.CheckResult) : Html :=
  let status := match result with
    | .kept => html%{Requirement met}
    | .broken => html%{<strong>Requirement violated</strong>}
    | .unreadable => html%{<strong>Unreadable</strong>}
    | .incomplete => html%{<strong>Incomplete</strong>}
  html%{<span>{check} · {status}</span>}

private def modelView (e : ModelEvaluation) : Html :=
  html%{<li>{stepLink e.scenario e.step e.action}{outcome e.check e.result}</li>}

private def responseText (value : Json) : String :=
  if (fromJson? (α := Response) value).isOk then label (str value) else value.compress

private def resultView (e : Evaluation) : Html :=
  let difference := if e.expected == e.actual then Html.empty else html%{<caption>Responses differ</caption>}
  html%{<li>{stepLink e.scenario e.step e.action}{outcome e.check e.result}
    <table class="responses">{difference}
      <thead><tr><th scope="col">Expected response</th><th scope="col">Actual response</th></tr></thead>
      <tbody><tr><td>{responseText e.expected}</td><td>{responseText e.actual}</td></tr></tbody></table>
    <small>Run <code class="inline-code">{e.run}</code></small></li>}

private def requirementView (book : Book) (row : Requirement) : Html :=
  let inspected := if row.inspections == 0 then Html.empty else
    evidence "Output inspections" #[.text (toString row.inspections)]
  let gap := if row.gap then html%{<p>No recorded implementation evidence.</p>} else Html.empty
  let model := checkList "model-checks" "Model checks" row.modelResults (·.result == .kept) modelView
  let driver := checkList "driver-results" "SUT checks" row.evaluations (·.result == .kept) resultView
  html%{<div class="audit-entry" id={row.code} data-gap={toString row.gap} data-driver={toString row.evaluated}>
    {book.linkTo "index.html" row.id}
    <div class="audit-evidence">{gap}{driver}{inspected}{model}
      {evidenceFor book row.id (file := "index.html")}</div></div>}

private def page (book : Book) (rows : Array Requirement) (status : UInt32) : String := Id.run do
  let mut nav := Html.empty
  let mut sections := Html.empty
  for (id, number, title, prefixCode) in [("rules", "01", "Rules", "R"), ("laws", "02", "Laws", "L")] do
    let mut groups := Html.empty
    for (owner, i) in book.chapters.zipIdx do
      let items := rows.filter fun row => row.code.startsWith prefixCode &&
        book.declarations[row.id]?.any (field · "chapter" == field owner "id")
      if items.isEmpty then continue
      groups := groups ++ html%{<div class="chapter" data-owner={toString i}>
        <h3>{note (text owner "title")}</h3><div class="box">{items.map (requirementView book)}</div></div>}
    if groups.isEmpty then continue
    nav := nav ++ sectionLink id number title
    sections := sections ++ html%{<section id={id}><div class="section-title">{sectionTitle number title}</div>
      {groups}<p class="audit-empty">No matching requirements in this view.</p></section>}
  let result := if status == 0 then html%{All {toString (rows.map (·.evaluations.size)).sum} SUT checks passed.}
    else if status == 1 then html%{<strong>The SUT violated a requirement.</strong>}
    else html%{<strong>The SUT checks were incomplete.</strong>}
  let article := html%{<h1>Conformance audit</h1>
    <div class="audit-intro"><p><a href="index.html">← Back to the rulebook</a></p>
    <p>Reglur is the system under test (SUT). {result}</p>
    <p>{summary rows}.</p>
    <p>Expand SUT checks to compare Reglur's actual replies with Lean's predictions.
      Model checks test the predictions alone. Each list shows only the steps where the rule applies.</p>
    <p>A gap means the audit recorded no output inspection or readable driver result for a requirement.
      Other tests may exercise it.</p>
    <div class="audit-filters" role="radiogroup" aria-label="Show requirements">
    <label><input type="radio" name="view" checked/> All requirements</label>
    <label><input type="radio" name="view" id="observed"/> Implementation evidence</label>
    <label><input type="radio" name="view" id="driver"/> SUT checks</label>
    <label><input type="radio" name="view" id="gaps"/> Gaps</label>
    </div></div>{sections}{credits book.data}}
  let tools := html%{<a href="audit.json" download>Download JSON</a>}
  let data := Json.mkObj (["chapters", "inlineCodePattern", "generatorVersion"].map fun key =>
    (key, field book.data key))
  return renderPage data "Conformance audit · Reglur" nav article tools (styles := include_str "Audit.css")

private def inspectLinks (book audit : String) (rows : Array Requirement) : Except String Unit := do
  let forward := (book.splitOn "href=\"audit.html#").drop 1
  let sections := (audit.splitOn "<div class=\"audit-entry\" id=\"").drop 1
  unless forward.length == rows.size && sections.length == rows.size do
    throw "the audit and the rulebook must link every requirement"
  for row in rows, link in forward, entry in sections do
    let number := (entry.splitOn "\"").headD ""
    let some back := (entry.splitOn "href=\"")[1]? | throw s!"missing return link for {number}"
    let urls := ("audit.html#" ++ (link.splitOn "\"").headD "", (back.splitOn "\"").headD "")
    unless row.code == number && (rules_for% [Evidence.auditLinks]).permits number urls do
      throw s!"incorrect audit links for {row.code}"
    let links : Evidence.Links := ⟨!row.illustrations.isEmpty, !row.selections.isEmpty, !row.proofs.isEmpty⟩
    let headings := (if row.inspections > 0 then ["Output inspections"] else []) ++ Evidence.headings links
    let shown := ((entry.splitOn "<dt>").drop 1).map fun part => (part.splitOn "</dt>").headD ""
    unless shown == headings do throw s!"incorrect audit headings for {row.code}"
    let tables := (entry.splitOn "<table class=\"responses\">").drop 1
    unless tables.length == row.evaluations.size do throw s!"missing response comparison for {row.code}"
    for table in tables, e in row.evaluations do
      let body := (table.splitOn "</table>").headD ""
      let cells := fun tag => ((body.splitOn tag).drop 1).map fun part => (part.splitOn "<").headD ""
      let columns := (cells "<th scope=\"col\">", body.contains "<caption>")
      let values := [e.expected, e.actual].map fun v => (Html.text (responseText v)).render
      unless columns == Evidence.responseColumns e.trace && cells "<td>" == values do
        throw s!"incorrect response comparison for {row.code} in {e.run}"

def run (directory : System.FilePath) (driver : String) (args : List String) : IO UInt32 := do
  let data ← IO.ofExcept rulebook.reportData
  let inspections ← IO.ofExcept (inspectEdition rulebook)
  let events ← IO.mkRef #[]
  let status ← rulebook.holdToLaws driver args.toArray (← Reglur.randomWord)
    (onEvaluation := some fun event => events.modify (·.push event))
  let observations ← events.get
  let index := Book.index data
  let rows ← IO.ofExcept (inventory index inspections observations)
  let report := Json.mkObj [
    ("generatorVersion", field data "generatorVersion"), ("revision", toJson Reglur.generatorRevision),
    ("driverStatus", toJson status.toNat), ("requirements", toJson rows)]
  let json := report.pretty
  IO.ofExcept do verifyResults data (← Json.parse json) observations
  let companion ← try
    pure (if (← (directory / "index.pdf").metadata).type == .file then some "index.pdf" else none)
  catch _ => pure none
  let book := Reglur.Reader.render data companion (hasAudit := true)
  let audit := page index rows status
  IO.ofExcept (inspectLinks book audit rows)
  IO.FS.createDirAll directory
  IO.FS.writeFile (directory / "audit.json") json
  IO.FS.writeFile (directory / "index.html") book
  IO.FS.writeFile (directory / "audit.html") audit
  IO.println (summary rows)
  if status == 0 then IO.ofExcept (checkBaseline (coverage rows))
  return status

end Audit

def main (args : List String) : IO UInt32 := do
  let directory :: driver :: rest := args | do
    IO.eprintln "usage: audit DIRECTORY DRIVER [ARGUMENTS...]"
    return 2
  Audit.run directory driver rest
