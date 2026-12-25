import Reglur.Audit

namespace Reglur.Audit
open Lean Reader

private def stepLink (scenario : String) (step : Nat) (action : String) (run := "") : Html :=
  let number := ((scenario.drop 1).dropWhile (· == '0')).toString
  let href := if number.toNat?.isSome then s!"index.html#step-{number}-{step}" else s!"#{run}-{step}"
  html%{<a href={href}>{serial scenario}<span>Step {toString step}: {action}</span></a>}

private def outcome (check : String) (result : CheckResult) : Html :=
  let status := match result with
    | .kept => html%{Requirement met}
    | .broken => html%{<strong>Requirement violated</strong>}
    | .unreadable => html%{<strong>Unreadable</strong>}
    | .incomplete => html%{<strong>Incomplete</strong>}
  html%{<span>{check} · {status}</span>}

private def modelView (e : ModelEvaluation) : Html :=
  html%{<li>{stepLink e.scenario e.step e.action}{outcome e.check e.result}</li>}

def responseText (book : Book) (value : Json) : String :=
  if (entries book.data "responseCases").any (field · "name" == value) then label (str value)
  else value.compress

private def resultView (book : Book) (e : Evaluation) : Html :=
  let difference := if e.responsesMatch then Html.empty else html%{<caption>Responses differ</caption>}
  let comparison := if e.predicted then html%{
    <table class="responses">{difference}
      <thead><tr><th scope="col">Expected response</th><th scope="col">Actual response</th></tr></thead>
      <tbody><tr><td>{responseText book e.expected}</td><td>{responseText book e.actual}</td></tr></tbody></table>}
    else html%{<small>No unique prediction. Actual response: <code>{e.actual.compress}</code></small>}
  html%{<li>{stepLink e.scenario e.step e.action e.run}{outcome e.check e.result}{comparison}
    <small><a href={s!"#{e.run}-{e.step}"}>View observations · <code>{e.run}</code></a></small></li>}

private def shown (evaluations : Array Evaluation) : Array Evaluation :=
  let passes := evaluations.filter (·.result == .kept)
  if passes.size <= 32 then evaluations else
    passes.extract 0 3 ++ evaluations.filter (·.result != .kept)

private def results (book : Book) (evaluations : Array Evaluation) : Html :=
  let sample := shown evaluations
  if sample.size == evaluations.size then
    checkList "driver-results" "SUT checks" evaluations (·.result == .kept) (resultView book)
  else
    let passes := evaluations.countP (·.result == .kept)
    let attrs := if passes == evaluations.size then #[] else #[("open", "")]
    html%{<details class="driver-results" {...attrs}><summary>SUT checks
      <span>{s!"{passes} of {evaluations.size} passed"}</span></summary>
      <p>First three passes and all other outcomes. Download JSON for every result.</p>
      <ul>{sample.map (resultView book)}</ul></details>}

private def requirementView (book : Book) (row : Requirement) : Html :=
  let inspected := if row.inspections == 0 then Html.empty else
    evidence "Output inspections" #[.text (toString row.inspections)]
  let gap := if row.gap then html%{<p>No recorded implementation evidence.</p>} else Html.empty
  let model := checkList "model-checks" "Model checks" row.modelResults (·.result == .kept) modelView
  html%{<div class="audit-entry" id={row.code} data-gap={toString row.gap} data-driver={toString row.evaluated}>
    {book.linkTo "index.html" row.id}
    <div class="audit-evidence">{gap}{results book row.evaluations}{inspected}{model}
      {evidenceFor book row.id (file := "index.html")}</div></div>}

private def observationView (run : String) (step : Json) : Html :=
  let i := (field step "step").compress
  let before := text step "beforeOrigin"
  let prediction := field step "prediction"
  let request := if field step "together" == .bool true then "Simultaneous requests" else "Request"
  let checks := (entries step "results").filterMap fun finding => do
    let result ← (fromJson? (field finding "result")).toOption
    return html%{<li>{outcome (text finding "check") result}</li>}
  let skipped := (entries step "unvisited").map str
  let tail := if skipped.isEmpty then Html.empty else
    html%{<p>Not evaluated: {Reading.enumerate skipped.toList}</p>}
  let observers := (entries step "observers").filterMap fun name => do
    let actual := field (field step "after") (str name)
    let some expected := ((field prediction "sightings").getObjVal? (str name)).toOption | none
    guard (!sameJson expected actual)
    return html%{<table class="responses"><caption>{str name}</caption>
      <thead><tr><th>Model prediction</th><th>SUT observation</th></tr></thead>
      <tbody><tr><td>{expected.pretty}</td><td>{actual.pretty}</td></tr></tbody></table>}
  html%{<div id={s!"{run}-{i}"}><h4>{s!"Step {i} · Before: {before}"}</h4>
    <p>{request}: <code>{(field step "request").compress}</code></p>
    <p>Actual response: <code>{(field step "returned").compress}</code></p>
    {observers}<ul>{checks}</ul>{tail}
    <details><summary>Full observation</summary><pre>{step.pretty}</pre></details></div>}

private def attemptView (attempt : Json) : Html :=
  let run := text attempt "run"
  let heading := s!"{text attempt "scenario"} · {text attempt "mode"} · {text attempt "outcome"} · {run}"
  let steps := (entries attempt "observations").map (observationView run)
  let detail := if text attempt "outcome" == "completed" then Html.empty else
    html%{<p>{s!"Steps without observations: {(field attempt "unobservedSteps").compress}"}</p>
      <pre>{(field attempt "detail").pretty}</pre>}
  html%{<details class="attempt"><summary>{heading}</summary>{steps}{detail}</details>}

private def scopeView (book : Book) (scope : CheckScope) : Html :=
  let origin := match scope.key with
    | none => "No declaration recorded"
    | some key => key
  let extra := if scope.requirement.any fun key => book.requirements.any (text · "id" == key) then Html.empty
    else html%{<div class="audit-evidence">{results book scope.evaluations}</div>}
  html%{<div class="audit-entry"><a href={"index.html#" ++ scope.code}>{serial scope.code}{note scope.title}</a>
    <small>{origin} · {scope.description}</small>{extra}</div>}

private def runs (report : Report) : Html :=
  let linked := report.checks.foldl (fun runs check =>
    (shown check.evaluations).foldl (fun all e => all.insert e.run) runs) ({} : Std.HashSet String)
  let attempts := report.attempts.zipIdx.filterMap fun (attempt, i) => do
    guard (i < 32 || text attempt "outcome" != "completed" || linked.contains (text attempt "run"))
    return attemptView attempt
  let notice := if attempts.size == report.attempts.size then Html.empty else
    html%{<p>Showing {toString attempts.size} of {toString report.attempts.size} runs, including
      every disagreement and interruption. Download JSON for the complete list.</p>}
  html%{{notice}{attempts}}

def page (book : Book) (report : Report) (redacted := false) : String := Id.run do
  let rows := report.requirements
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
  let count := (report.checks.map (·.evaluations.size)).sum
  let result := if report.status == 0 then
      if count == 0 then html%{The selected comparisons passed.}
      else html%{All {toString count} SUT checks passed.}
    else if report.status == 1 then html%{<strong>The audit found a disagreement.</strong>}
    else html%{<strong>The SUT checks were incomplete.</strong>}
  let omissions := if redacted then html%{<p>Private fields and driver diagnostics are withheld.</p>} else Html.empty
  let problems := report.problems.map fun (reason : String) => html%{<li>{reason}</li>}
  let name := text book.data "name"
  nav := nav ++ sectionLink "scope" "03" "Check coverage" ++ sectionLink "runs" "04" "Runs"
  let article := html%{<h1>Conformance audit</h1>
    <div class="audit-intro"><p><a href="index.html">← Back to the rulebook</a></p>
    <p>{name} · System under test (SUT). {result}</p><ul>{problems}</ul>{omissions}
    <p>{summary rows}.</p>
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
      {runs report}</section>{credits book.data}}
  let tools := html%{<a href="audit.json" download>Download JSON</a>}
  let data := Json.mkObj (["chapters", "inlineCodePattern", "generatorVersion"].map fun key =>
    (key, field book.data key))
  return renderPage data ("Conformance audit · " ++ name) nav article tools (styles := include_str "Audit.css")

end Reglur.Audit
