import Reglur.Html.Requirements
import Reglur.Html.Resources

namespace Reglur.Reader
open Lean

private def person (x : Json) :=
  if (field x "name").isNull then text x "role" else s!"{text x "name"} ({text x "role"})"

private def stepSources (b : Book) (s : Json) : Html :=
  let links := (entries s "sources").filterMap fun source => do
    let x ← b.declarations[str source]?
    let code ← b.codes[str source]?
    let kind := label (text x "kind")
    let title := stepTitle b x
    some html%{<a href={"#" ++ code} title={title} aria-label={s!"{kind} {code}: {title}"}>
      {kind} {serial code}<svg viewBox="0 0 16 16" aria-hidden="true"><path d="M3 13 13 3M5 3h8v8"></path></svg></a>}
  if links.isEmpty then .empty else html%{<div class="step-sources">{links}</div>}

private def modelCheck (b : Book) (check : Json) : Html :=
  let i := (field check "index").getNat?.toOption.getD 0
  let source := str ((entries b.data "checkSources")[i]?.getD .null)
  let code := b.codes.getD source ("C" ++ num (i+1))
  let title := str ((entries b.data "checks")[i]?.getD .null)
  let status := text check "status"
  let result := if status == "kept" then
      html%{<svg class="kept" viewBox="0 0 16 16" role="img" aria-label="Kept">
        <title>Kept</title><path d="M2.5 8.5 6 12 13.5 4"></path></svg>}
    else html%{<strong>{status.capitalize}</strong>}
  html%{<li><a href={"#" ++ code}>{serial code}{note title}</a>{result}</li>}

private def stepContext (b : Book) (s : Json) : Html :=
  let sources := stepSources b s
  let checks := entries s "modelChecks"
  if sources.isEmpty && checks.isEmpty then .empty else
  let kept := (checks.filter (text · "status" == "kept")).size
  let attrs := if kept == checks.size then #[] else #[("open", "")]
  let count := if kept == checks.size then s!"{kept} kept" else s!"{kept} of {checks.size} kept"
  let models := if checks.isEmpty then Html.empty else
    html%{<details class="model-checks" {...attrs}><summary>Model checks <span>{count}</span></summary>
      <ul>{checks.map (modelCheck b)}</ul></details>}
  html%{<div class="step-context">{sources}{models}</div>}

private def row (b : Book) (i j : Nat) (s : Json) (tracks : Array Column) (opening : Option Json) : Html :=
  let id := s!"step-{i}-{j}"
  let setup := field s "setup" == .bool true
  let route := field s "interaction"
  let sender := if text s "kind" == "event" then "Event" else
    if (field route "requester").isNull then "" else person (field route "requester") ++ " → " ++ text route "system"
  let notices := (entries route "notifications").map fun n =>
    html%{<span class="route delivery">{text route "system"} → {person (field n "recipient")}: {text n "message"}</span>}
  let response := if setup || !(s.getObjVal? "response").isOk then Html.empty else
    let v := field s "response"
    let shown := if v.getStr?.isOk && field s "stringResponse" != .bool true then label (str v) else v.compress
    html%{<span class="literal-value">{shown}</span>}
  let pictures := (entries b.data "objects").filterMap fun o =>
    if field o "example" != toJson i || field o "step" != toJson j then none else
      some (illustration o (text o "description") (.text s!"Expected {text o "relationship"} · {text o "observer"}"))
  let inputs := if (field s "inputs").isNull then Html.empty else html%{<pre>{(field s "inputs").pretty}</pre>}
  let views := (entries s "views").map fun v =>
    html%{<details><summary>{label (text v "name")} · Before → After</summary><pre>{v.pretty}</pre></details>}
  let detail := stepContext b s ++ html%{<div data-observation>{inputs}{views}</div>} ++ .ofArray pictures
  let cells := tracks.map fun c =>
    let body := if setup then (opening.map (c.cell · true)).getD .empty else c.cell s false
    html%{<td class="track">{body}</td>}
  html%{<tr id={id} class={if setup then "step setup" else "step"} data-expand>
    <td><span class="route">{sender}</span><span class="step-title">{(text s "text").capitalize}</span></td>
    <td class="response"><span data-response>{response}</span>{notices}</td>{cells}</tr>
    <tr class="expanded" id={id ++ "-detail"}><td colspan={toString (tracks.size+2)}>
      <div class="step-detail">{detail}</div></td></tr>}

def examples (b : Book) : Html :=
  let builder := if (entries b.data "processes").isEmpty then Html.empty else
    html%{<details id="builder" hidden><summary>Build a scenario</summary></details>}
  let scenarios := b.items "scenario"
  let written := (entries b.data "examples").zipIdx.map fun (ex,i) =>
    let code := "E" ++ num (i+1)
    let x := (scenarios[i]?.filter (b.code · == code)).getD .null
    let steps := entries ex "steps"
    let tracks := columns b steps
    let first := steps.findIdx fun s => field s "setup" != Json.bool true
    let rows := steps.zipIdx.map fun (s,j) =>
      row b (i+1) (j+1) s tracks (if j+1 == first then steps[first]? else none)
    let table := html%{<div class="journal"><table class="step-table">
      <thead><tr><th class="label">Step</th><th class="label">Expected response</th>{tracks.map Column.heading}</tr></thead>
      <tbody>{rows}</tbody></table></div>}
    let refs := evidence "Illustrates" ((entries x "targets").map (b.link ∘ str))
    let more := (entries ex "steps").map fun s =>
      html%{<li>{text s "text"}{stepSources b s}</li>}
    let definitions := html%{<p>{note (text x "description")}</p><ol>{more}</ol>}
    let attrs := if i == 0 then #[("open", "")] else #[]
    html%{<details id={code} class="example" {...attrs}><summary>{serial code}{note (text ex "title")}</summary>
      <div class="inside">{layers table definitions (statement x) "View scenario definition"}{refs}</div></details>}
  if written.isEmpty then builder else builder ++ html%{<div class="box">{written}</div>}

end Reglur.Reader
