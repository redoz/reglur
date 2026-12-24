import ReglurSpec

/-! Record what the self-rulebook inspected and what its driver actually reported. -/

open Lean ReglurSpec Reglur.Reader

namespace Audit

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
      let published : Evidence.Trace := ⟨result.run, result.scenario, result.step, result.check,
        result.expected.compress, result.actual.compress, finding result.result⟩
      unless (rules_for% [Evidence.trace]).permits expected published do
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
  let mut model : Std.HashMap String Nat := {}
  for story in examples do
    for step in entries story "steps" do
      for check in entries step "modelChecks" do
        let index ← check.getObjValAs? Nat "index"
        let some source := selections[index]? | throw "unknown model check"
        let id := str source
        model := model.insert id (model.getD id 0 + 1)
  let related := fun kind id => (book.items kind).filterMap fun entry => do
    guard ((entries entry "targets").contains (.str id))
    return book.code entry
  let mut rows := #[]
  for requirement in book.requirements do
    let id ← requirement.getObjValAs? String "id"
    let owner := field requirement "chapter"
    let some sectionInfo := book.chapters.find? (field · "id" == owner) | throw s!"unknown chapter: {id}"
    let row : Requirement := {
      id
      code := book.code requirement
      title := text requirement "title"
      chapterTitle := text sectionInfo "title"
      illustrations := related "scenario" id
      proofs := related "proof" id
      selections := selections.zipIdx.filterMap fun (source, i) =>
        if source == .str id then some ("C" ++ num (i + 1)) else none
      modelChecks := model.getD id 0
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
   ``Publication.actionMap, ``Publication.capabilities, ``Publication.sourceLink,
   ``Publication.printEdition, ``Publication.leanSource, ``Publication.itemNumbers,
   ``Publication.sourceLines, ``Publication.domainSource, ``Publication.examples,
   ``Publication.stepNumbers, ``Publication.vocabulary, ``Publication.visibleNote,
   ``Publication.pdfLink, ``Publication.domainNotes, ``Publication.runDiagram,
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

private def links (label : String) (codes : Array String) : Html :=
  let items := codes.map fun code => html%{<a href={"index.html#" ++ code}>{code}</a>}
  if codes.isEmpty then .empty else
    html%{<span>{label}: {Html.ofList (items.toList.intersperse (.text ", "))}</span>}

private def resultView (e : Evaluation) : Html :=
  let destination := "index.html#step-" ++ ((e.scenario.drop 1).dropWhile (· == '0')).toString ++
    "-" ++ toString e.step
  let outcome := match e.result with
    | .kept => html%{Kept}
    | .broken => html%{<strong>Broken</strong>}
    | .unreadable => html%{<strong>Unreadable</strong>}
    | .incomplete => html%{<strong>Incomplete</strong>}
  let response := fun value => if (fromJson? (α := Response) value).isOk then label (str value) else value.compress
  html%{<li><a href={destination}>{e.scenario} · Step {toString e.step}: {e.action}</a> · {e.check} · {outcome}
    <small>Run <code>{e.run}</code></small>
    <div>Expected response: <code>{response e.expected}</code></div>
    <div>Actual response: <code>{response e.actual}</code></div></li>}

private def requirementView (row : Requirement) : Html :=
  let model := if row.modelChecks == 0 then Html.empty else
    html%{<span>Model evaluations: {toString row.modelChecks}</span>}
  let inspected := if row.inspections == 0 then Html.empty else
    html%{<span>Output inspections: {toString row.inspections}</span>}
  let gap := if row.gap then html%{<span>No recorded implementation evidence</span>} else Html.empty
  let details := if row.evaluations.isEmpty then Html.empty else
    let attrs := if row.evaluations.all (·.result == .kept) then #[] else #[("open", "")]
    html%{<details {...attrs}><summary>Driver results ({toString row.evaluations.size})</summary>
      <ul>{row.evaluations.map resultView}</ul></details>}
  html%{<section id={row.code} data-gap={toString row.gap} data-driver={toString row.evaluated}>
    <a href={"index.html#" ++ row.code}><code>{row.code}</code><span>{row.title}</span></a>
    <div class="meta">{gap}{inspected}{links "Illustrations" row.illustrations}
      {links "Proofs" row.proofs}{links "Selected checks" row.selections}{model}</div>{details}</section>}

private def page (version : String) (rows : Array Requirement) (status : UInt32) : String := Id.run do
  let mut groups : Array Html := #[]
  let mut heading := ""
  let mut body : Array Html := #[]
  for row in rows do
    let title := row.chapterTitle ++ (if row.code.startsWith "R" then " · Rules" else " · Laws")
    if title != heading then
      if !body.isEmpty then groups := groups.push html%{<article><h2>{heading}</h2>{body}</article>}
      heading := title
      body := #[]
    body := body.push (requirementView row)
  groups := groups.push html%{<article><h2>{heading}</h2>{body}</article>}
  let result := if status == 0 then html%{The driver run kept every selected law.}
    else if status == 1 then html%{<strong>The driver run broke a law.</strong>}
    else html%{<strong>The driver run was incomplete.</strong>}
  let html := html%{<html lang="en"><head><meta charset="utf-8"/>
    <meta name="viewport" content="width=device-width, initial-scale=1"/>
    <title>Conformance audit · Reglur</title><style>{Html.raw (include_str "Audit.css")}</style></head>
    <body><nav><a href="index.html">← Reglur</a><a href="audit.json">Download JSON</a><small>{version}</small></nav>
    <h1>Conformance audit</h1><p>{summary rows}. {result}</p>
    <p>Inspections check generated output. Driver results show which laws Reglur evaluated on actual replies.
      A conditional law can hold even when its condition was false.</p>
    <p>A gap means this audit recorded neither kind of evidence. Other tests may exercise the requirement.</p>
    <label><input type="radio" name="view" checked/> All requirements</label>
    <label><input type="radio" name="view" id="observed"/> Implementation evidence</label>
    <label><input type="radio" name="view" id="driver"/> Driver replies</label>
    <label><input type="radio" name="view" id="gaps"/> Gaps</label>
    {groups}</body></html>}
  return "<!doctype html>\n" ++ html.render

private def inspectLinks (book audit : String) (rows : Array Requirement) : Except String Unit := do
  let forward := (book.splitOn "href=\"audit.html#").drop 1
  let sections := (audit.splitOn "<section id=\"").drop 1
  unless forward.length == rows.size && sections.length == rows.size do
    throw "the audit and the rulebook must link every requirement"
  for row in rows, link in forward, entry in sections do
    let number := (entry.splitOn "\"").headD ""
    let some back := (entry.splitOn "href=\"")[1]? | throw s!"missing return link for {number}"
    let urls := ("audit.html#" ++ (link.splitOn "\"").headD "", (back.splitOn "\"").headD "")
    unless row.code == number && (rules_for% [Evidence.auditLinks]).permits number urls do
      throw s!"incorrect audit links for {row.code}"

def run (directory : System.FilePath) (driver : String) (args : List String) : IO UInt32 := do
  let data ← IO.ofExcept rulebook.reportData
  let inspections ← IO.ofExcept (inspectEdition rulebook)
  let events ← IO.mkRef #[]
  let status ← rulebook.holdToLaws driver args.toArray (← Reglur.randomWord)
    (onEvaluation := some fun event => events.modify (·.push event))
  let observations ← events.get
  let rows ← IO.ofExcept (inventory (Book.index data) inspections observations)
  let report := Json.mkObj [
    ("generatorVersion", field data "generatorVersion"), ("revision", toJson Reglur.generatorRevision),
    ("driverStatus", toJson status.toNat), ("requirements", toJson rows)]
  let json := report.pretty
  IO.ofExcept do verifyResults data (← Json.parse json) observations
  let companion ← try
    pure (if (← (directory / "index.pdf").metadata).type == .file then some "index.pdf" else none)
  catch _ => pure none
  let book := Reglur.Reader.render data companion (hasAudit := true)
  let audit := page (text data "generatorVersion") rows status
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
