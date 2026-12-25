import Reglur.Html.Requirements
import Reglur.Reading.Model

namespace Reglur.Reader
open Lean

private def bounds (x : Json) : String :=
  let lo := (field x "min").compress
  let hi := (field x "max").compress
  if lo == hi then
    "Exactly " ++ lo
  else if hi == "null" then
    lo ++ " or more"
  else
    lo ++ " to " ++ hi

/-- Only checked references count. Follow helpers once, including recursive definitions. -/
private def references (b : Book) (root : Json) : Std.HashSet String := Id.run do
  let mut seen := {}
  let mut pending := #[root]
  while let some x := pending.back? do
    pending := pending.pop
    for ref in entries x "refs" do
      let #[_, .str id] := array ref
        | continue
      if seen.contains id then continue
      seen := seen.insert id
      if let some d := b.declarations[id]? then
        if text d "kind" == "definition" then pending := pending.push d
  return seen

private abbrev Uses := Array (Json × Std.HashSet String)

private def referenceLinks (b : Book) (uses : Uses) (x : Json) : Array Html :=
  let id := text x "id"
  uses.filterMap fun (requirement, refs) =>
    let names :=
      (entries x "fields").filterMap fun f =>
        let name := text f "name"
        if refs.contains (id ++ "." ++ name) then some (words name) else none
    if names.isEmpty && ! refs.contains id then
      none
    else
      let fields :=
        if names.isEmpty then
          Html.empty
        else
          html%{<small>Uses: {Reading.enumerate names.toList}</small>}
      let source := text requirement "id"
      let more := evidenceFor b source
      let evidenceLinks :=
        if more.isEmpty then
          Html.empty
        else
          html%{<details><summary>Evidence</summary>{more}</details>}
      some html%{<div class="use">{b.link source}{fields}{evidenceLinks}</div>}

private def referenceButton (name target : String) (links : Array Html) (compact := false) : Html :=
  if links.isEmpty then
    .empty
  else
    let panel := target ++ "-references"
    let count := if links.size == 1 then "1 reference" else s!"{links.size} references"
    html%{<button class="reference-count" type="button" popovertarget={panel} popovertargetaction="show"
        interestfor={panel} aria-label={count ++ " to " ++ name}>
      <svg viewBox="0 0 24 24" aria-hidden="true"><path d="M10 13a5 5 0 0 0 7 0l4-4a5 5 0 0 0-7-7l-2 2M14 11a5 5 0 0 0-7 0l-4 4a5 5 0 0 0 7 7l2-2"></path></svg>
      {if compact then toString links.size else count}</button>
    <div class="references" id={panel} popover="auto" role="group" aria-labelledby={panel ++ "-title"}>
      <div class="reference-heading"><h5 id={panel ++ "-title"}>{name} · {count}</h5>
        <button type="button" popovertarget={panel} popovertargetaction="hide" aria-label="Close references">×</button></div>
      {links}</div>}

private def sourceButton (x : Json) (target name : String) : Html :=
  if (text x "statement").isEmpty then
    .empty
  else
    let title := "View source for " ++ name
    html%{<button class="source-button" type="button" popovertarget={target} title={title} aria-label={title}>
    <svg viewBox="0 0 24 24" aria-hidden="true"><path d="M7 7 2 12l5 5M17 7l5 5-5 5M14 4l-4 16"></path></svg>
  </button>}

private def definition (x : Json) (target name : String) (selected : Bool) : Html :=
  let description := text x "description"
  let paper :=
    if !selected || description.isEmpty then
      Html.empty
    else
      html%{<div class="paper">{note description}</div>}
  let source := statement x
  let more :=
    if source.isEmpty then
      Html.empty
    else
      html%{<div class="source-panel" id={target} popover="auto" role="dialog" aria-labelledby={target ++ "-title"} data-layer="Lean">
      <div class="reference-heading"><h5 id={target ++ "-title"}>{name}</h5>
        <button type="button" popovertarget={target} popovertargetaction="hide" aria-label="Close source" autofocus>×</button></div>
      {source}</div>}
  html%{<div class="domain-detail" data-layer="Definitions">{paper}{more}</div>}

private def domainName (b : Book) (id : String) : String :=
  let x := b.declarations.getD id .null
  let name := label (text x "name")
  if (b.items (text x "kind")).any
      (fun other => text other "id" != id && label (text other "name") == name) then
    id
  else
    name

private def domainItem (b : Book) (uses : Uses) (x : Json) (panel : String) : Html :=
  let id := text x "id"
  let name := domainName b id
  let position := field (field (field b.data "conceptMap") "positions") id
  let column := text position "column"
  let links := referenceLinks b uses x
  let selected := (entries b.data "diagramNotes").contains (.str id)
  let description := text x "description"
  let title :=
    if selected || description.isEmpty then
      Html.text name
    else
      html%{<span tabindex="0" data-tip={description}>{name}</span>}
  let detail := definition x panel name selected
  if text x "kind" == "entity" then
    let titles := field (field b.data "conceptMap") "snapshots"
    let memberships :=
      (entries x "snapshots").map fun snapshot =>
        let id := str snapshot
        html%{<span data-snapshot={id}>{text titles id}</span>}
    let included :=
      if memberships.isEmpty then
        Html.empty
      else
        html%{<div class="memberships">In {memberships}</div>}
    html%{<div class="subject" data-column={column}>
      <div data-domain={id} class="node">
        <h4>{title}{sourceButton x panel name}</h4>
        {fields b x true}{included}{referenceButton name panel links}</div>
      {detail}</div>}
  else
    let source := text x "source"
    let target := text x "target"
    let endpoint := fun side entity opposite key =>
      let count := bounds (field x key)
      let meaning := s!"{domainName b entity} per {domainName b opposite}: {count}"
      html%{<small data-end={side} aria-label={meaning}>{count}</small>}
    html%{<div class="association" data-from={source} data-to={target} data-column={column} data-parallel={text position "parallel"}>
      <div data-domain={id} class="edge">
        <b>{title}{sourceButton x panel name}</b>
        {endpoint "source" source target "perTarget"}
        {endpoint "target" target source "perSource"}
        {referenceButton name panel links true}</div>
      {detail}</div>}

private def domainDiagram (b : Book) : Html := Id.run do
  let map := field b.data "conceptMap"
  let sheets := entries map "sheets"
  let svg := text map "svg" ++ String.join (sheets.toList.map (text · "svg"))
  let overview :=
    if svg.isEmpty then
      Html.empty
    else
      html%{<div class="illustration" role="img" aria-label={text map "description"} hidden="hidden">{Html.raw svg}</div>}
  let uses := b.requirements.map fun x => (x, references b x)
  let bands := entries map "bands"
  let rows :=
    if bands.isEmpty then
      #[b.items "entity" ++ b.items "relationship"]
    else
      bands.map fun band => (array band).filterMap fun id => b.declarations[str id]?
  let renderRow := fun (row : Array Json) (i : Nat) =>
    let items := row.zipIdx.map fun (x, j) => domainItem b uses x s!"domain-source-{i}-{j}"
    if sheets.isEmpty then
      html%{<div class="domain-band">{items}</div>}
    else
      let arrows :=
        (row.zip items).extract 1 row.size
          |>.map fun (x, item) =>
            let target := text x "target"
            html%{<div class="outgoing">{item}<a data-destination={target}>{domainName b target}</a></div>}
      html%{<div class="domain-band">{items[0]?.getD .empty}<div>{arrows}</div></div>}
  let mut groups := #[]
  let bands := rows.zipIdx.map fun (row, i) => renderRow row i
  if sheets.isEmpty then
    groups := bands
  else
    let mut start := 0
    for sheet in sheets do
      let stop := start + (entries sheet "rows").size
      groups := groups.push html%{<div class="domain-sheet">{bands.extract start stop}</div>}
      start := stop
  if groups.isEmpty && overview.isEmpty then return .empty
  return
    html%{<div id="concept-map">
    <header hidden="hidden">
      <button type="button" class="map-fields" aria-controls="domain-fields" aria-expanded="false">Show properties</button>
      <button type="button" class="map-open" title="Expand domain model" aria-label="Expand domain model"
     aria-haspopup="dialog">
        <svg viewBox="0 0 24 24" aria-hidden="true"><path d="M4 10V4h6m4 0h6v6m0 4v6h-6m-4 0H4v-6"></path></svg>
      </button>
    </header>
    <div class="map-frame"><div class="map-canvas">
      {overview}<div id="domain-fields" class="graph"><svg class="connections" aria-hidden="true"></svg>{groups}</div>
    </div></div>
  </div>}

def lifecycle (b : Book) (x : Json) (i : Nat) : Html :=
  let name :=
    label (text (b.declarations.getD (text x "entity") .null) "name") ++ " "
      ++ words (text x "field")
  let svg := text x "svg"
  let edges :=
    (entries x "edges").zipIdx.map fun (edge, j) =>
      let fromState := label (str (array edge)[0]!)
      let toState := label (str (array edge)[1]!)
      let reasons := array ((entries x "explanations")[j]?.getD .null)
      let body :=
        reasons.map fun r =>
          let outcomes :=
            (entries r "outcomes").map fun o =>
              let accepted := field o "accepted" == Json.bool true
              let result := if accepted then "Changes to " ++ toState else "Stays " ++ fromState
              let condition :=
                if (entries r "outcomes").size == 1 then
                  Html.empty
                else
                  html%{<strong>{prose (text o "condition")}</strong><br/>}
              html%{<div class={if accepted then "outcome accepted" else "outcome"}>{condition}{result}
          <span>Expected response {prose (text o "response")}</span></div>}
          Html.ofArray outcomes ++ evidence "Decision" #[b.link (text r "decision")]
            ++ evidence "Effect" #[b.link (text r "effect")]
      let proofs := array ((entries x "proofs")[j]?.getD .null)
      let targets :=
        proofs.flatMap fun proof => entries (b.declarations.getD (str proof) .null) "targets"
      let links :=
        evidenceList [
          ("Proved by", proofs.map (b.link ∘ str)),
          ("Requirements", targets.toList.eraseDups.toArray.map (b.link ∘ str))
        ]
      let title := html%{<span class="state-value">{fromState} → {toState}</span>}
      let id := s!"transition-{i}-{j + 1}"
      if reasons.isEmpty && links.isEmpty && svg.isEmpty then
        html%{<div id={id}>{title}</div>}
      else
        html%{<details class="edge-info" id={id}><summary>{title}</summary>{body}{links}</details>}
  let terminal := String.intercalate ", " ((entries x "terminal").toList.map (label ∘ str))
  let legend :=
    "Start: " ++ label (text x "initial")
      ++ (if terminal.isEmpty then "" else " · Final: " ++ terminal)
  let visual :=
    if svg.isEmpty then
      html%{<p>{legend}</p>}
    else
      html%{<div class="diagram" data-layer="Visual" role="group" aria-label={name ++ ". " ++ legend}>{Html.raw svg}</div>}
  html%{<div class="life" data-domain={text x "id"}><h3>{name}</h3>
    {visual}{edges}{inspectLean (statement x)}</div>}

def domain (b : Book) : Html :=
  domainDiagram b ++ .ofArray (((b.items "lifecycle").zipIdx 1).map fun (x, i) => lifecycle b x i)

end Reglur.Reader
