import Reglur.Html.Requirements

namespace Reglur.Reader
open Lean

private def owner (b : Book) (x : Json) :=
  toString (b.chapters.findIdx (field · "id" == field x "chapter"))

private def entity (b : Book) (id : String) (alt := false) : Html :=
  let x := b.declarations.getD id .null
  let symbol := if alt then "M12 3 2 8l10 5 10-5zM2 12l10 5 10-5M2 16l10 5 10-5" else "M3 5h18v14H3zM3 10h18M9 10v9"
  html%{<div data-domain={id} data-owner={owner b x} class={if alt then "node alt" else "node"}>
    <h4><svg viewBox="0 0 24 24" aria-hidden="true"><path d={symbol}></path></svg>{label (text x "name")}</h4>
    {fields x true}</div>}

private def bounds (x : Json) : String :=
  let lo := (field x "min").compress
  let hi := (field x "max").compress
  if lo == hi then "Exactly " ++ lo else if hi == "null" then lo ++ " or more" else lo ++ " to " ++ hi

private def graph (b : Book) (left right : String) (rels : Array Json) : Html :=
  let edges := rels.map fun r =>
    html%{<div data-domain={text r "id"} data-owner={owner b r} class="edge">
      <b>{label (text r "name")}</b><div></div><small><span>{bounds (field r "perSource")}</span>
      <span>{bounds (field r "perTarget")}</span></small></div>}
  let caption := String.intercalate " " (rels.toList.map (text · "description"))
  html%{<div class="graph"><div class="pair">{entity b left}<div class="edges">{edges}</div>
    {entity b right true}</div><p class="caption">{note caption}</p></div>}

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
  let visual := Html.raw (text x "svg")
  html%{<div class="life" data-domain={text x "id"}><h3>{name}</h3>
    {layers ("life-" ++ toString i) visual (legend ++ .ofArray edges) (statement x) "Visual"}</div>}

def domain (b : Book) : Html := Id.run do
  let relations := b.items "relationship"
  let mut remaining := relations
  let mut graphs := #[]
  while let some r := remaining[0]? do
    let same := fun x => field x "target" == field r "target" && field x "source" == field r "source"
    let (group, rest) := remaining.partition same
    remaining := rest
    let order := fun x => (field x "sourceOrder").getNat?.toOption.getD 0
    graphs := graphs.push (graph b (text r "target") (text r "source") (group.qsort (order · < order ·)))
  for x in b.items "entity" do
    unless relations.any (fun r => field x "id" == field r "source" || field x "id" == field r "target") do
      graphs := graphs.push html%{<div class="graph">{entity b (text x "id")}</div>}
  let descriptions := (b.items "entity").map fun x =>
    html%{<div class="chapter" data-owner={owner b x}><h3>{label (text x "name")}</h3>
      <p>{note (text x "description")}</p>{fields x}</div>}
  let associations := relations.map fun r =>
    let noun := fun k => label (text (b.declarations.getD (text r k) .null) "name")
    html%{<div class="chapter" data-owner={owner b r}><h4>{label (text r "name")}</h4>
      <p>{noun "source"} → {noun "target"}: {bounds (field r "perSource")}<br/>
      {noun "target"} → {noun "source"}: {bounds (field r "perTarget")}</p>{note (text r "description")}</div>}
  let formal := (b.items "entity" ++ relations).map fun x =>
    let body := statement x
    if body.isEmpty then Html.empty else
      html%{<div class="chapter" data-owner={owner b x}>{body}</div>}
  let model := if graphs.isEmpty then Html.empty else
    layers "domain" (.ofArray graphs) (.ofArray (descriptions ++ associations)) (.ofArray formal) "Visual"
  return model ++ .ofArray (((b.items "lifecycle").zipIdx 1).map fun (x,i) => lifecycle b x i)

end Reglur.Reader
