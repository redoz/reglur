import Reglur.Html.Book
import Reglur.Reading.Model
import Reglur.Reading.Occurrences

namespace Reglur.Reader
open Lean

private def why : Html :=
  html%{<span class="why" role="img" aria-label="Why this response?" title="Why this response?"></span>}

private def branch (down question : Html) (x : Json) (path : Array Html) : Html :=
  let outcome := html%{<small>Expected response</small>{prose (text x "response")}}
  if path.isEmpty then
    html%{<div class="fork">{down}<span class="answer">{outcome}</span></div>}
  else
    html%{<details class="branch"><summary class="fork">{down}{question}
      <span class="answer">{outcome}{why}</span></summary><ol>{path}</ol></details>}

private def activity (root : Json) : Html := Id.run do
  if root.isNull then return .empty
  let mut node := root
  let mut edge := ""
  let mut rows := #[]
  let mut path := #[]
  while !node.isNull do
    let down := html%{<span class="down">{edge}</span>}
    if !(field node "response").isNull then
      rows := rows.push (branch down .empty node path)
      break
    let exit := text node "exit"
    if exit != "yes" && exit != "no" then return .empty
    let condition := text node "guard"
    let question := if condition.startsWith "`" then note condition else prose condition
    let reason := fun (direction : String) =>
      html%{<li>{question} <b>{direction.capitalize}</b></li>}
    let prompt :=
      html%{<span class="question">{question}</span><span class="arrow">{exit.capitalize}</span>}
    rows := rows.push (branch down prompt (field node exit) (path.push (reason exit)))
    let next := if exit == "yes" then "no" else "yes"
    path := path.push (reason next)
    edge := next.capitalize
    node := field node next
  return
    html%{<div class="activity" role="group" aria-label="Activity diagram"><div class="start"></div>{rows}</div>}

private def decisions (rows : Array Json) : Html :=
  if rows.isEmpty then
    .empty
  else
    let body :=
      rows.map fun r =>
        html%{<tr><td>{prose (text r "condition")}</td><td>{prose (text r "response")}</td></tr>}
    html%{<table class="decisions"><thead><tr><th class="label">Condition</th>
    <th class="label">Expected response</th></tr></thead><tbody>{body}</tbody></table>}

private def fieldPreview (b : Book) (entity field : Json) : Array (String × String) := Id.run do
  for id in [text field "typeId", text entity "id"] do
    let some decl := b.declarations[id]?
      | continue
    if !(text decl "preview").isEmpty
        || !(text (decl.getObjValD "sourceView") "statement").isEmpty then
      return #[
        ("data-preview", id), ("data-tip", text field "name" ++ " : " ++ text field "type"),
        ("tabindex", "0")
      ]
  return #[]

def fields (b : Book) (x : Json) (anchors := false) : Html :=
  .ofArray <| (entries x "fields").map fun f =>
    let name := text f "name"
    let key := name == text x "key"
    let attrs := if anchors then #[("data-domain", text x "id" ++ "." ++ name)] else #[]
    let type :=
      match text f "type" with
      | "String" => "Text"
      | "Nat" => "Whole number"
      | "Bool" => "Yes / no"
      | "Int" => "Integer"
      | t => words t
    let badge := if key then html%{<span class="key">ID</span>} else Html.empty
    html%{<div class="row" {...attrs} {...fieldPreview b x f}><span>{label (if key then text x "keyLabel" else name)} {badge}</span>
      <span class="type">{type}</span></div>}

private def meaning (b : Book) (m : Json) : Html := Id.run do
  if m.isNull then return .empty
  let x := b.declarations.getD (text m "declaration") .null
  let mut body := fields b x
  if !(text m "explanation").isEmpty then body := prose (text m "explanation")
  if !(field m "responses").isNull then
    let options := (entries m "responses").map fun r => html%{<li>{prose (str r)}</li>}
    let table := decisions (entries m "responseTable")
    let more :=
      if table.isEmpty then
        Html.empty
      else
        html%{<details><summary>Expected response</summary>The first matching row gives the expected response.{table}</details>}
    body := html%{The expected response must be one of the following:<ul>{options}</ul>{more}}
  let formal := statement x
  if body.isEmpty && formal.isEmpty then return .empty
  return
    html%{<details class="meaning"><summary>{text m "term"}</summary>{body}{inspectLean formal}</details>}

private def conditionGroups (c : Json) : Html :=
  .ofArray <| (entries c "groups").map fun group =>
    let heading := text group "heading"
    let lines := (entries group "lines").map fun line => prose (str line)
    if heading.isEmpty then
      html%{<span class="condition-group">{lines}</span>}
    else
      let items := lines.map fun line => html%{<span role="listitem">{line}</span>}
      html%{<span class="condition-group"><strong>{prose heading}:</strong><span role="list">{items}</span></span>}

private def clause (b : Book) (c : Json) (visual : Bool) : Html :=
  let condition := text c "when"
  let heading := if condition.isEmpty then Html.empty else html%{<h5>{prose condition}:</h5>}
  let lines := (entries c "requirements").map fun r => prose (str r)
  let sentences :=
    if lines.isEmpty then
      conditionGroups c
    else if lines.size == 1 then
      Html.ofArray lines
    else
      html%{<ul>{lines.map fun r => html%{<li>{r}</li>}}</ul>}
  let body :=
    if visual then
      activity (field c "activity")
    else
      sentences ++ decisions (entries c "decisions") ++ meaning b (field c "meaning")
  if body.isEmpty then
    .empty
  else
    html%{<div class="clause">{heading}<div class={if condition.isEmpty then "" else "scope"}>{body}</div></div>}

def description (s : String) : Html := Id.run do
  let mut rest := s
  let mut body := Html.empty
  repeat
    let parts := rest.splitOn "\n\n```"
    let intro := (parts.headD "").trimAscii.toString
    if !intro.isEmpty then body := body ++ html%{<p>{note intro}</p>}
    if parts.length < 2 then break
    let lines := (String.intercalate "\n\n```" parts.tail!).splitOn "\n"
    let code := lines.drop 1 |>.takeWhile (· != "```")
    body := body ++ html%{<pre data-language={lines.headD ""}>{String.intercalate "\n" code}</pre>}
    rest := "\n\n" ++ String.intercalate "\n" (lines.drop (code.length + 2))
  return body

def evidenceFor (b : Book) (id : String) (showMissing := false) (file := "") : Html :=
  let related := fun kind =>
    (b.items kind).filterMap fun y =>
      if (entries y "targets").contains (.str id) then some (b.linkTo file (text y "id")) else none
  let checks :=
    (entries b.data "checkSources").zipIdx.filterMap fun (source, i) =>
      if str source != id then
        none
      else
        let n := "C" ++ num (i + 1)
        let title := str (entries b.data "checks")[i]!
        some html%{<a href={file ++ "#" ++ n}>{serial n}{note title}</a>}
  let links :=
    evidence "Illustrated by" (related "scenario") ++ evidence "Checked by" checks
      ++ evidence "Proved by" (related "proof")
  if showMissing && links.isEmpty then
    html%{<p class="unlinked">No linked scenario, check or proof.</p>}
  else
    links

private def claim (b : Book) (x : Json) : Html :=
  let id := text x "id"
  let code := b.code x
  let refs := evidenceFor b id (showMissing := true)
  let audit :=
    if b.hasAudit then
      html%{<p><a href={"audit.html#" ++ code}>View implementation evidence</a></p>}
    else
      Html.empty
  let tag :=
    match text x "kind" with
    | "invariant" => html%{<span class="tag">At every observation</span>}
    | "transition" => html%{<span class="tag">Before and after</span>}
    | _ => Html.empty
  let reading := fun visual =>
    let body := Html.ofArray ((entries x "reading").map (clause b · visual))
    if body.isEmpty then Html.empty else html%{<div class="reading">{body}</div>}
  let definitions := description (text x "description") ++ reading false
  html%{<details id={code} class="claim" data-source={id}><summary>{tag}{serial code}{note (text x "title")}</summary>
    <div class="inside">{layers (reading true) definitions (statement x)}{refs}{audit}</div></details>}

def occurrences (b : Book) (x : Json) : Html := Id.run do
  let occ := field (field b.data "occurrences") (text x "id")
  let checked := (entries occ "requirements").map (b.link ∘ str)
  let mut rows := #[]
  for (ex, i) in (entries b.data "examples").zipIdx 1 do
    let links :=
      (entries occ "positions").filterMap fun pos => do
        let #[a, j] := array pos
          | none
        guard (a == toJson i)
        return html%{<a href={s!"#step-{i}-{j.compress}"}>Step {j.compress}</a>}
    if !links.isEmpty then
      let code := "S" ++ num i
      rows :=
        rows.push
          html%{<div class="occurrence">{serial code}
        <span><a href={"#" ++ code}>{note (text ex "title")}</a><span class="step-links">{links}</span></span></div>}
  let refs := evidenceList [("Requirements checked", checked), ("Scenarios", rows)]
  if rows.isEmpty then return refs ++ html%{<p>No written scenario uses this step.</p>}
  return refs

def stepTitle (b : Book) (x : Json) : String := Id.run do
  let template := text x "template"
  let mut title := if template.isEmpty then label (text x "title") else template
  let extra :=
    (entries x "inputs").filterMap fun k =>
      let key := "{" ++ str k ++ "}"
      if title.contains key then none else some key
  -- Keep the noun once in phrases such as “account {accountNumber}”.
  for e in b.items "entity" do
    let noun := (text e "name").toLower
    let key := text e "key"
    let token := "{" ++ key ++ "}"
    if (words key).startsWith (noun ++ " ") then
      title := title.replace (noun ++ " " ++ token) token
    else if text e "keyLabel" == noun ++ " " ++ key then
      title := title.replace (noun ++ " " ++ token) ("{" ++ noun ++ "}")
  if !extra.isEmpty then title := title ++ ": " ++ String.intercalate ", " extra.toList
  for k in entries x "inputs" do
    title := title.replace ("{" ++ str k ++ "}") ("{" ++ words (str k) ++ "}")
  return title.capitalize

/--
These implications are independent. In particular, several failed validation
conditions may require the same refusal. No first-match order is implied.
-/
def actionMap (b : Book) (x : Json) : Html :=
  let occ := field (field b.data "occurrences") (text x "id")
  let branches :=
    (entries occ "requirements").filterMap fun ref => do
      let rule ← b.declarations[str ref]?
      let c ← Reading.responseClause? rule
      let outcome := field c "outcome"
      let lines := (entries outcome "conditions").map fun line => prose (str line)
      let conditions := if lines.isEmpty then conditionGroups c else Html.ofArray lines
      let fails := field outcome "anyFails" == .bool true
      let trigger :=
        if fails then
          (if lines.size == 1 then "If violated" else "If any fail")
        else if lines.size == 1 then
          "If true"
        else
          "If all hold"
      return
        html%{<details class="implication" data-rule={b.code rule}><summary>
      <span class="premise">{conditions}</span><span class="implies">{trigger}</span>
      <span class="conclusion">{prose (text outcome "response")}{why}</span></summary>
      <div class="support">{evidence "Rule" #[b.link (str ref)]}{evidenceFor b (str ref)}
        {inspectLean (statement rule)}</div></details>}
  let proofs :=
    (entries occ "exhaustive").filterMap fun ref => do
      let code ← b.codes[str ref]?
      let proof ← b.declarations[str ref]?
      return
        html%{<a href={"#" ++ code} title={text proof "title"}>Proved exhaustive by {serial code}</a>}
  let coverage :=
    if proofs.isEmpty then
      Html.empty
    else
      html%{<figcaption class="coverage">{proofs}<span>For every input, these rules permit exactly one response.</span></figcaption>}
  if branches.isEmpty then
    .empty
  else
    html%{<figure class="action-map"><div class="guide">Response conditions checked in written scenarios.
      Read each row independently.</div>{branches}{coverage}</figure>}

def modelDecisions (b : Book) (x : Json) : Html :=
  let links :=
    (b.items "proof").filterMap fun proof => do
      guard ((entries proof "usedBy").contains (field x "id"))
      return b.link (text proof "id")
  evidence "Model decisions" links

private def step (b : Book) (x : Json) : Html :=
  let code := b.code x
  let name := stepTitle b x
  let requester :=
    if (field x "requesterRole").isNull then
      Html.empty
    else
      html%{<p><b>Requested by:</b> {text x "requesterRole"}</p>}
  let responses :=
    if (field x "responses").isNull then
      html%{See the definition of <code class="inline-code">{text x "handler"}</code>.}
    else
      prose (String.intercalate "; " ((entries x "responses").toList.map str))
  let r := field x "reaction"
  let drawing :=
    if r.isNull then
      Html.empty
    else
      illustration r
        (s!"If the collection is empty, there are no announcements. Otherwise, expect \
          {text r "announcement"} for each item in {text r "collection"}.")
        "Expected announcements"
  let map := actionMap b x
  let visual := drawing ++ activity (field x "activity") ++ map
  let attrs := if map.isEmpty then #[] else #[("open", "")]
  let source := statement (b.declarations.getD (text r "source") .null)
  let cause := inspectLean source (text r "collection")
  let definitions :=
    html%{{description (text x "description")}{requester}
    <p><b>Expected response:</b> {responses}</p>{modelDecisions b x}{description (text r "description")}{cause}{occurrences b x}}
  html%{<li><details id={code} class="claim" data-source={text x "id"} {...attrs}><summary>{serial code}<span data-step-title>{name}</span></summary>
    <div class="inside">{layers visual definitions (statement x)}</div></details></li>}

def grouped (b : Book) (kind : String) : Html :=
  let list := if kind == "laws" then b.items "invariant" ++ b.items "transition" else b.items "rule"
  .ofArray <| b.chapters.zipIdx.map fun (c, i) =>
    let owned := fun x => field x "chapter" == field c "id"
    let steps := fun kind title =>
      let localSteps := (b.items kind).filter owned
      let heading :=
        if (b.items "event").isEmpty then Html.empty else html%{<h4 class="label">{title}</h4>}
      if localSteps.isEmpty then
        Html.empty
      else
        html%{{heading}<ol class="box numbered actions">{localSteps.map (step b)}</ol>}
    if kind == "actions" then
      let actions := steps "action" "Actions" ++ steps "event" "Events"
      let heading := if i == 0 then Html.empty else html%{<h3>{note (text c "title")}</h3>}
      if actions.isEmpty then
        Html.empty
      else
        html%{<div class="chapter" data-owner={toString i}>{heading}{actions}</div>}
    else
      let claims := (list.filter owned).map (claim b)
      let heading := note (text c "title")
      let body := html%{{description (text c "description")}<div class="box">{claims}</div>}
      if claims.isEmpty then
        Html.empty
      else if b.chapters.size == 1 then
        body
      else
        html%{<details class="chapter" data-owner={toString i}><summary>{heading}</summary>{body}</details>}

private def casePanel (id : String) (heading body : Html) : Html :=
  html%{<div class="case-panel" id={id} aria-labelledby={id ++ "-title"}>
    <div class="reference-heading"><h5 id={id ++ "-title"}>{heading}</h5>
      <button type="button" popovertarget={id} popovertargetaction="hide" aria-label="Close">×</button></div>
    {body}</div>}

private def goalDetails (b : Book) (goal : Json) : Html :=
  let names := fun key => Reading.enumerate ((entries goal key).toList.map str)
  let line := fun (title value : String) =>
    if value.isEmpty then Html.empty else html%{<p>{title}: {value}</p>}
  let relations :=
    (entries goal "links").map fun link =>
      let target := b.declarations.getD (text link "target") .null
      let verb := if text link "kind" == "include" then " includes " else " extends "
      let point := text link "point"
      let condition := if point.isEmpty then "" else s!" at {point} when {text link "condition"}"
      html%{<p>{text goal "title"}{verb}<a href={"#" ++ b.code target}>{text target "title"}</a>{condition}.</p>}
  let incoming := fun kind =>
    (b.items "useCase").filterMap fun other => do
      guard ((entries other "links").any fun link =>
        text link "kind" == kind && field link "target" == field goal "id")
      return b.link (text other "id")
  let refs := fun key => (entries goal key).map (b.link ∘ str)
  let steps := fun key =>
    (entries goal key).map fun id =>
      let step := b.declarations.getD (str id) .null
      let code := b.code step
      html%{<a href={"#" ++ code}>{serial code}<span data-step-title>{stepTitle b step}</span></a>}
  let links :=
    evidenceList [
      ("Included by", incoming "include"), ("Extended by", incoming "extend"),
      ("Before", refs "preconditions"), ("On success", refs "success"),
      ("Guarantees", refs "guarantees"), ("Requirements", refs "requirements"),
      ("Illustrated by", refs "scenarios"), ("Actions in scenarios", steps "actions"),
      ("Events in scenarios", steps "events")
    ]
  let title := html%{{serial (b.code goal)}{note (text goal "title")}}
  casePanel (b.code goal) title
    html%{{line "Actors" (names "actors")}{line "Intent" (text goal "intent")}
      {line "Extension points" (names "points")}{relations}{links}}

private def actorGoals (b : Book) (i : Nat) (group : Json) : Html :=
  let id := "actor-" ++ toString i
  let parents := Reading.enumerate ((entries group "specializes").toList.map str)
  let inheritance := if parents.isEmpty then "" else s!" (also acts as {parents})"
  let links :=
    (entries group "requests").map fun r =>
      let code := b.codes.getD (text r "declaration") ""
      html%{<li><a href={"#" ++ code}>{text r "action"}</a></li>}
  casePanel id (.text (text group "role" ++ inheritance)) html%{<ul>{links}</ul>}

def useCases (b : Book) : Html :=
  let goals := b.items "useCase"
  let map := field b.data "useCaseMap"
  if map.isNull then
    .empty
  else
    let codes := (entries map "goals").toList.map fun id => b.codes.getD (str id) ""
    let roles := (entries b.data "useCases").mapIdx (actorGoals b)
    let drawing :=
      diagramViewer "use-case-map" "Use cases"
        html%{<div class="illustration" role="group" aria-label={text map "system"}
          data-goals={String.intercalate " " codes}>{Html.raw (text map "svg")}{roles}{goals.map (goalDetails b)}</div>}
    if goals.isEmpty then
      html%{<h3>Use cases</h3><p>These requests can still be refused.</p>{drawing}}
    else
      drawing

end Reglur.Reader
