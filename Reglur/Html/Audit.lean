import Reglur.Audit.Rows

namespace Reglur.Audit
open Lean Reader

private def stepLink (scenario : String) (step : Nat) (action : String) (run := "") : Html :=
  let number := ((scenario.drop 1).dropWhile (· == '0')).toString
  let href :=
    if number.toNat?.isSome then s!"index.html#step-{number}-{step}" else s!"#{run}-{step}"
  html%{<a href={href}>{serial scenario}<span>Step {toString step}: {action}</span></a>}

private def outcome (check : String) (result : CheckResult) : Html :=
  let status :=
    match result with
    | .kept => html%{Requirement met}
    | .broken => html%{<strong>Requirement violated</strong>}
    | .unreadable => html%{<strong>Unreadable</strong>}
    | .incomplete => html%{<strong>Incomplete</strong>}
  html%{<span>{check} · {status}</span>}

private def modelView (e : ModelEvaluation) : Html :=
  html%{<li>{stepLink e.scenario e.step e.action}{outcome e.check e.result}</li>}

def responseText (book : Book) (value : Json) : String :=
  if (entries book.data "responseCases").any (field · "name" == value) then
    label (str value)
  else
    value.compress

private def resultView (book : Book) (e : Evaluation) : Html :=
  let difference :=
    if e.responsesMatch then Html.empty else html%{<caption>Responses differ</caption>}
  let comparison :=
    if e.predicted then
      html%{
    <table class="responses">{difference}
      <thead><tr><th scope="col">Expected response</th><th scope="col">Actual response</th></tr></thead>
      <tbody><tr><td>{responseText book e.expected}</td><td>{responseText book e.actual}</td></tr></tbody></table>}
    else
      html%{<small>No unique prediction. Actual response: <code>{e.actual.compress}</code></small>}
  html%{<li>{stepLink e.scenario e.step e.action e.run}{outcome e.check e.result}{comparison}
    <small><a href={s!"#{e.run}-{e.step}"}>View observations · <code>{e.run}</code></a></small></li>}

private def slot (code : String) := Html.raw s!"<!--audit:{code}-->"

private def results (code : String) (counts : Tally) : Html :=
  if counts.total == 0 then
    .empty
  else
    let attrs := if counts.kept == counts.total then #[] else #[("open", "")]
    let notice :=
      if counts.kept <= 32 then
        Html.empty
      else
        html%{<p>First three passes and all other outcomes. Download JSON for every result.</p>}
    html%{<details class="driver-results" {...attrs}><summary>SUT checks
    <span>{s!"{counts.kept} of {counts.total} passed"}</span></summary>
    {notice}<ul>{slot code}</ul></details>}

private def requirementView (book : Book) (row : Requirement) : Html :=
  let inspected :=
    if row.inspections == 0 then
      Html.empty
    else
      evidence "Output inspections" #[.text (toString row.inspections)]
  let gap := if row.gap then html%{<p>No recorded implementation evidence.</p>} else Html.empty
  let model :=
    checkList "model-checks" "Model checks" row.modelResults (·.result == .kept) modelView
  html%{<div class="audit-entry" id={row.code} data-gap={toString row.gap} data-driver={toString row.evaluated}>
    {book.linkTo "index.html" row.id}
    <div class="audit-evidence">{gap}{results row.code row.evaluations}{inspected}{model}
      {evidenceFor book row.id (file := "index.html")}</div></div>}

private def observationView (run : String) (step : Json) : Html :=
  let i := (field step "step").compress
  let before := text step "beforeOrigin"
  let prediction := field step "prediction"
  let request := if field step "together" == .bool true then "Simultaneous requests" else "Request"
  let groups :=
    if (field step "groupChecks").isNull then
      Html.empty
    else
      let codes := (entries step "groupChecks").toList.map str
      html%{<p>Group checks: {if codes.isEmpty then "No readable result" else Reading.enumerate codes}</p>}
  let checks :=
    (entries step "results").filterMap fun finding => do
      let result ← (fromJson? (field finding "result")).toOption
      return html%{<li>{outcome (text finding "check") result}</li>}
  let skipped := (entries step "unvisited").map str
  let tail :=
    if skipped.isEmpty then
      Html.empty
    else
      html%{<p>Not evaluated: {Reading.enumerate skipped.toList}</p>}
  let observers :=
    (entries step "observers").filterMap fun name => do
      let actual := field (field step "after") (str name)
      let some expected := ((field prediction "sightings").getObjVal? (str name)).toOption
        | none
      guard (! sameJson expected actual)
      return
        html%{<table class="responses"><caption>{str name}</caption>
      <thead><tr><th>Model prediction</th><th>SUT observation</th></tr></thead>
      <tbody><tr><td>{expected.pretty}</td><td>{actual.pretty}</td></tr></tbody></table>}
  html%{<div id={s!"{run}-{i}"}><h4>{s!"Step {i} · Before: {before}"}</h4>
    <p>{request}: <code>{(field step "request").compress}</code></p>
    <p>Actual response: <code>{(field step "returned").compress}</code></p>
    {observers}{groups}<ul>{checks}</ul>{tail}
    <details><summary>Full observation</summary><pre>{step.pretty}</pre></details></div>}

private def attemptView (attempt : Json) : Html :=
  let run := text attempt "run"
  let heading :=
    s!"{text attempt "scenario"} · {text attempt "mode"} · {text attempt "outcome"} · {run}"
  let steps := (entries attempt "observations").map (observationView run)
  let detail :=
    if text attempt "outcome" == "completed" then
      Html.empty
    else
      html%{<p>{s!"Steps without observations: {(field attempt "unobservedSteps").compress}"}</p>
      <pre>{(field attempt "detail").pretty}</pre>}
  html%{<details class="attempt"><summary>{heading}</summary>{steps}{detail}</details>}

private def scopeView (book : Book) (scope : CheckScope) : Html :=
  let origin :=
    match scope.key with
    | none => "No declaration recorded"
    | some key => key
  let extra :=
    if scope.requirement.any fun key => book.requirements.any (text · "id" == key) then
      Html.empty
    else
      html%{<div class="audit-evidence">{results scope.code scope.evaluations}</div>}
  html%{<div class="audit-entry"><a href={"index.html#" ++ scope.code}>{serial scope.code}{note scope.title}</a>
    <small>{origin} · {scope.description}</small>{extra}</div>}

private def testView (test : TestResult) : Html :=
  let outcome :=
    match test.outcome with
    | .passed => html%{Passed}
    | .skipped => html%{<strong>Skipped</strong>}
    | .failed => html%{<strong>Failed</strong>}
  let identity := test.id?.map (fun id => html%{<small>{id}</small>})
  html%{<li><a href={test.source} rel="noopener noreferrer">{test.name}</a>
    {identity.getD .empty} · {outcome}</li>}

private def externalView (book : Book) (evidence : External) : Html :=
  let groups := evidence.groups
  let clauses :=
    evidence.clauses.map fun clause =>
      let owner :=
        match book.chapters.find? (text · "id" == clause.target) with
        | some entry => html%{<small>{text entry "title"}</small>}
        | none => book.linkTo "index.html" clause.target
      let results :=
        clause.groups.map fun group =>
          let tests := groups.getD (clause.suite, group) #[]
          let issues := tests.countP (·.outcome != .passed)
          let note := if issues == 0 then "" else s!" · {issues} failed or skipped"
          html%{<details><summary>{clause.suite} / {group} · {toString tests.size}{note}</summary>
        <ol>{tests.map testView}</ol></details>}
      html%{<div class="outside">{owner}<h3>{clause.title}</h3><p>{clause.statement}</p>{results}</div>}
  html%{<section id="external"><div class="section-title">{sectionTitle "05" "External tests"}</div>
    <p>{evidence.summary}. These suites check the clauses below independently.
      They do not count as driver results or output inspections.</p>{clauses}</section>}

private def template
    (book : Book) (report : Report) (redacted : Bool) (implementation : Implementation)
    : String := Id.run do
  let rows := report.requirements
  let mut nav := Html.empty
  let mut sections := Html.empty
  for (id, number, title, prefixCode)
      in [("rules", "01", "Rules", "R"), ("laws", "02", "Laws", "L")] do
    let mut groups := Html.empty
    for (owner, i) in book.chapters.zipIdx do
      let items :=
        rows.filter fun row =>
          row.code.startsWith prefixCode
            && book.declarations[row.id]?.any (field · "chapter" == field owner "id")
      if items.isEmpty then continue
      groups :=
        groups
          ++ html%{<div class="chapter" data-owner={toString i}>
        <h3>{note (text owner "title")}</h3><div class="box">{items.map (requirementView book)}</div></div>}
    if groups.isEmpty then continue
    nav := nav ++ sectionLink id number title
    sections :=
      sections
        ++ html%{<section id={id}><div class="section-title">{sectionTitle number title}</div>
      {groups}<p class="audit-empty">No matching requirements in this view.</p></section>}
  let count := (report.checks.map (·.evaluations.total)).sum
  let result :=
    if report.status == 0 then
      if count == 0 then
        html%{The selected comparisons passed.}
      else
        html%{All {toString count} SUT checks passed.}
    else if report.status == 1 then
      html%{<strong>The audit found a disagreement.</strong>}
    else
      html%{<strong>The SUT checks were incomplete.</strong>}
  let omissions :=
    if redacted then
      html%{<p>Private fields and driver diagnostics are withheld.</p>}
    else
      Html.empty
  let name := text book.data "name"
  let identity := fun (title : String) (value : Option String) =>
    match value with
    | none => Html.empty
    | some id => html%{<p>{title}: <code>{id}</code></p>}
  nav := nav ++ sectionLink "scope" "03" "Check coverage" ++ sectionLink "runs" "04" "Runs"
  if report.external.isSome then nav := nav ++ sectionLink "external" "05" "External tests"
  let outside := report.external.map fun e => html%{<p><a href="#external">{e.summary}</a></p>}
  let article :=
    html%{<h1>Conformance audit</h1>
    <div class="audit-intro"><p><a href="index.html">← Back to the rulebook</a></p>
    <p>{name} · System under test (SUT). {result}</p><ul>{slot "problems"}</ul>{omissions}
    {identity "SUT revision" implementation.revision?}
    {identity "Driver dependency digest" implementation.dependencyDigest?}
    <p>{summary rows}.</p>{outside.getD .empty}
    <p>Expand SUT checks to compare actual replies with Lean's predictions.
      Model checks test the predictions alone. A gap means there is no recorded output inspection
      or readable driver result for a requirement.</p>
    <div class="audit-filters" role="radiogroup" aria-label="Show requirements">
    <label><input type="radio" name="view" checked/> All requirements</label>
    <label><input type="radio" name="view" id="observed"/> Implementation evidence</label>
    <label><input type="radio" name="view" id="driver"/> SUT checks</label>
    <label><input type="radio" name="view" id="gaps"/> Gaps</label>
    </div></div>{sections}
    <section id="scope"><div class="section-title">{sectionTitle "03" "Check coverage"}</div>
      {report.checks.map (scopeView book)}</section>
    <section id="runs"><div class="section-title">{sectionTitle "04" "Runs"}</div>
      <p>Comparison and law runs start independently. The initial view comes from the model.
        Later steps use the preceding SUT report. A simultaneous group has one final view.
        Compatible futures describe model states, not observed schedules.</p>
      {slot "attempts"}</section>{(report.external.map (externalView book)).getD .empty}{credits book.data}}
  let tools := html%{<a href="audit.json" download>Download JSON</a>}
  let data :=
    Json.mkObj (["chapters", "inlineCodePattern", "generatorVersion"].map fun key =>
      (key, field book.data key))
  return renderPage data ("Conformance audit · " ++ name) nav article tools
    (styles := include_str "Audit.css")

private def writeAttempts
    (file : IO.FS.Handle) (rows : Rows) (count : Nat) (linked : Std.HashSet String)
    : IO Unit := do
  let shown ← IO.mkRef 0
  rows.visit #["attempts"] count fun i line => do
    let attempt ← IO.ofExcept (Json.parse line)
    if i < 32 || text attempt "outcome" != "completed" || linked.contains (text attempt "run") then
      file.putStr (attemptView attempt).render
      shown.modify (· + 1)
  let n ← shown.get
  if n < count then
    file.putStr
      (html%{<p>Showing {toString n} of {toString count} runs, including
      every disagreement and interruption. Download JSON for the complete list.</p>}).render

private def writeResults
    (file : IO.FS.Handle) (book : Book) (rows : Rows) (sources : Array String) (counts : Tally)
    (linked : IO.Ref (Std.HashSet String))
    : IO Unit := do
  let limit := if counts.kept <= 32 then counts.kept else 3
  let kept ← IO.mkRef 0
  rows.visit sources counts.total fun _ line => do
    if counts.total == counts.kept && (← kept.get) == limit then return
    let e : Evaluation ← IO.ofExcept (Json.parse line >>= fromJson?)
    if e.result == .kept then
      if (← kept.get) == limit then return
      kept.modify (· + 1)
      linked.modify (·.insert e.run)
    file.putStr (resultView book e).render

/--
Fill the page in reading order. Only links to sampled passes need to
survive until the runs section: every other outcome is always shown.
-/
def Rows.writePage
    (rows : Rows) (path : System.FilePath) (book : Book) (report : Report) (redacted : Bool)
    (implementation : Implementation := {})
    : IO Unit := do
  let file ← IO.FS.Handle.mk path .write
  let linked ← IO.mkRef ({} : Std.HashSet String)
  let head :: sections := (template book report redacted implementation).splitOn "<!--audit:"
    | throw (IO.userError "missing audit template")
  file.putStr head
  for sectionText in sections do
    let code :: tail :: rest := sectionText.splitOn "-->"
      | throw (IO.userError "unterminated audit section")
    if code == "attempts" then
      writeAttempts file rows report.attempts (← linked.get)
    else if code == "problems" then
      rows.visit #[code] report.problems fun _ line => do
        let reason : String ← IO.ofExcept (Json.parse line >>= fromJson?)
        file.putStr (html%{<li>{reason}</li>}).render
    else if let some row := report.requirements.find? (·.code == code) then
      writeResults file book rows row.selections row.evaluations linked
    else if let some check := report.checks.find? (·.code == code) then
      writeResults file book rows #[code] check.evaluations linked
    else
      throw (IO.userError s!"unknown audit section: {code}")
    file.putStr (String.intercalate "-->" (tail :: rest))
  file.flush

end Reglur.Audit
