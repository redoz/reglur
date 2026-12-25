import Reglur.Html.Requirements

namespace Reglur.Reader
open Lean

private def owner (b : Book) (x : Json) :=
  toString (b.chapters.findIdx (field · "id" == field x "chapter"))

private def bounds (x : Json) : String :=
  let lo := (field x "min").compress
  let hi := (field x "max").compress
  if lo == hi then "Exactly " ++ lo else if hi == "null" then lo ++ " or more" else lo ++ " to " ++ hi

/-- Only checked references count. Follow helpers once, including recursive definitions. -/
private def references (b : Book) (root : Json) : Std.HashSet String := Id.run do
  let mut seen := {}
  let mut pending := #[root]
  while let some x := pending.back? do
    pending := pending.pop
    for ref in entries x "refs" do
      let #[_, .str id] := array ref | continue
      if seen.contains id then continue
      seen := seen.insert id
      if let some d := b.declarations[id]? then
        if text d "kind" == "definition" then pending := pending.push d
  return seen

private abbrev Uses := Array (Json × Std.HashSet String)

private def referenceLinks (b : Book) (uses : Uses) (x : Json) : Array Html :=
  let id := text x "id"
  uses.filterMap fun (requirement, refs) =>
    let names := (entries x "fields").filterMap fun f =>
      let name := text f "name"
      if refs.contains (id ++ "." ++ name) then some (words name) else none
    if names.isEmpty && !refs.contains id then none else
      let fields := if names.isEmpty then Html.empty else
        html%{<small>Uses: {String.intercalate " · " names.toList}</small>}
      let source := text requirement "id"
      let more := evidenceFor b source
      let evidenceLinks := if more.isEmpty then Html.empty else
        html%{<details><summary>Evidence</summary>{more}</details>}
      some html%{<div class="use">{b.link source}{fields}{evidenceLinks}</div>}

private def referenceButton (name target : String) (links : Array Html) : Html :=
  if links.isEmpty then .empty else
  let panel := target ++ "-references"
  let count := if links.size == 1 then "1 reference" else s!"{links.size} references"
  html%{<button class="reference-count" type="button" popovertarget={panel} popovertargetaction="show"
      interestfor={panel} aria-label={count ++ " to " ++ name}>
      <svg viewBox="0 0 24 24" aria-hidden="true"><path d="M10 13a5 5 0 0 0 7 0l4-4a5 5 0 0 0-7-7l-2 2M14 11a5 5 0 0 0-7 0l-4 4a5 5 0 0 0 7 7l2-2"></path></svg>
      {count}</button>
    <div class="references" id={panel} popover="auto" role="group" aria-labelledby={panel ++ "-title"}>
      <div class="reference-heading"><h5 id={panel ++ "-title"}>{name} · {count}</h5>
        <button type="button" popovertarget={panel} popovertargetaction="hide" aria-label="Close references">×</button></div>
      {links}</div>}

private def sourceButton (x : Json) (target : String) : Html :=
  if (text x "statement").isEmpty then .empty else
  let title := "View source for " ++ label (text x "name")
  html%{<button class="source-button" type="button" popovertarget={target} title={title} aria-label={title}>
    <svg viewBox="0 0 24 24" aria-hidden="true"><path d="M7 7 2 12l5 5M17 7l5 5-5 5M14 4l-4 16"></path></svg>
  </button>}

private def definition (x : Json) (target : String) (links : Array Html := #[]) : Html :=
  let name := label (text x "name")
  let description := text x "description"
  let paper := if description.isEmpty then Html.empty else
    html%{<div class="paper">{note description}</div>}
  let source := statement x
  let more := if source.isEmpty then Html.empty else
    html%{<div class="source-panel" id={target} popover="auto" role="dialog" aria-labelledby={target ++ "-title"} data-layer="Lean">
      <div class="reference-heading"><h5 id={target ++ "-title"}>{name}</h5>
        <button type="button" popovertarget={target} popovertargetaction="hide" aria-label="Close source" autofocus>×</button></div>
      {source}</div>}
  html%{<div class="domain-note" data-layer="Definitions">
    <div class="annotation">{paper}{referenceButton name target links}</div>{more}</div>}

private def entity (b : Book) (uses : Uses) (id target : String) (alt := false) : Html :=
  let x := b.declarations.getD id .null
  let name := label (text x "name")
  let symbol := if alt then "M12 3 2 8l10 5 10-5zM2 12l10 5 10-5M2 16l10 5 10-5" else "M3 5h18v14H3zM3 10h18M9 10v9"
  html%{<div class={if alt then "subject right" else "subject"}>
    <div data-domain={id} data-owner={owner b x} class={if alt then "node alt" else "node"}>
      <h4><svg viewBox="0 0 24 24" aria-hidden="true"><path d={symbol}></path></svg>
        {name}{sourceButton x target}</h4>
      {fields b x true}{referenceButton name target (referenceLinks b uses x)}</div>
    {definition x target}</div>}

private def graph (b : Book) (uses : Uses) (left right : String) (rels : Array Json) (id : String) : Html :=
  let edges := rels.zipIdx.map fun (r,i) =>
    let target := s!"{id}-{i}"
    html%{<div class="association" style={s!"--index:{i+1}"}>
      <div data-domain={text r "id"} data-owner={owner b r} class="edge">
        <b>{label (text r "name")}{sourceButton r target}</b><div></div>
        <small><span>{bounds (field r "perSource")}</span>
          <span>{bounds (field r "perTarget")}</span></small></div>
      {definition r target (referenceLinks b uses r)}</div>}
  html%{<div class="graph pair" style={s!"--count:{rels.size}"}>
    {entity b uses left (id ++ "-left")}{edges}{entity b uses right (id ++ "-right") true}</div>}

private def lifecycle (b : Book) (x : Json) (i : Nat) : Html :=
  let name := label (text (b.declarations.getD (text x "entity") .null) "name") ++ " " ++ words (text x "field")
  let edges := (entries x "edges").zipIdx.map fun (edge,j) =>
    let fromState := label (str (array edge)[0]!)
    let toState := label (str (array edge)[1]!)
    let reasons := array ((entries x "explanations")[j]?.getD .null)
    let body := reasons.map fun r =>
      let outcomes := (entries r "outcomes").map fun o =>
        let accepted := field o "accepted" == .bool true
        let result := if accepted then "Changes to " ++ toState else "Stays " ++ fromState
        let condition := if (entries r "outcomes").size == 1 then Html.empty else
          html%{<strong>{prose (text o "condition")}</strong><br/>}
        html%{<div class={if accepted then "outcome accepted" else "outcome"}>{condition}{result}
          <span>Expected response {prose (text o "response")}</span></div>}
      Html.ofArray outcomes ++ evidence "Decision" #[b.link (text r "decision")] ++
        evidence "Effect" #[b.link (text r "effect")]
    let title := html%{<span class="state-value">{fromState} → {toState}</span>}
    let id := s!"transition-{i}-{j+1}"
    if reasons.isEmpty then html%{<div id={id}>{title}</div>} else
      html%{<details class="edge-info" id={id}><summary>{title}</summary>{body}</details>}
  let terminal := String.intercalate ", " ((entries x "terminal").toList.map (label ∘ str))
  let legend := html%{<p>Start: {label (text x "initial")}{if terminal.isEmpty then "" else " · Final: " ++ terminal}</p>}
  let svg := text x "svg"
  let visual := if svg.isEmpty then Html.empty else
    html%{<div class="diagram" role="group" aria-label={name}>{Html.raw svg}</div>}
  html%{<div class="life" data-domain={text x "id"}><h3>{name}</h3>
    {layers visual (legend ++ .ofArray edges) (statement x) "View transitions"}</div>}

def domain (b : Book) : Html := Id.run do
  let relations := b.items "relationship"
  let uses := b.requirements.map fun x => (x, references b x)
  let mut remaining := relations
  let mut graphs := #[]
  while let some r := remaining[0]? do
    let same := fun x => field x "target" == field r "target" && field x "source" == field r "source"
    let (group, rest) := remaining.partition same
    remaining := rest
    let order := fun x => (field x "sourceOrder").getNat?.toOption.getD 0
    graphs := graphs.push (graph b uses (text r "target") (text r "source") (group.qsort (order · < order ·))
      s!"definition-graph-{graphs.size}")
  for x in b.items "entity" do
    unless relations.any (fun r => field x "id" == field r "source" || field x "id" == field r "target") do
      let target := s!"definition-graph-{graphs.size}"
      graphs := graphs.push html%{<div class="graph">{entity b uses (text x "id") target}</div>}
  let map := field b.data "conceptMap"
  let svg := text map "svg"
  let overview := if svg.isEmpty then Html.empty else
    html%{<div id="concept-map"><header><h3>How the concepts fit together</h3>
      <button type="button" class="map-open" title="Expand concept map" aria-label="Expand concept map"
          aria-haspopup="dialog" hidden="hidden">
        <svg viewBox="0 0 24 24" aria-hidden="true"><path d="M4 10V4h6m4 0h6v6m0 4v6h-6m-4 0H4v-6"></path></svg>
      </button></header>
      <div class="illustration" role="img" aria-label={text map "description"}>{Html.raw svg}</div></div>}
  return overview ++ .ofArray graphs ++ .ofArray (((b.items "lifecycle").zipIdx 1).map fun (x,i) => lifecycle b x i)

end Reglur.Reader
