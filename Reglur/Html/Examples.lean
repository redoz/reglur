import Reglur.Html.Requirements
import Reglur.Html.Resources

namespace Reglur.Reader
open Lean

private def person (x : Json) :=
  if (field x "name").isNull then text x "role" else s!"{text x "name"} ({text x "role"})"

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
  let sources := (entries s "sources").map (b.link ∘ str)
  let checks := (entries s "modelChecks").map fun check =>
    let index := (field check "index").getNat?.toOption.getD 0
    html%{<div>{checkLink b index} — {text check "status"}</div>}
  let issues := (entries s "modelChecks").filter (text · "status" != "kept")
  let attrs := if issues.isEmpty then #[] else #[("open", "")]
  let problems := if issues.isEmpty then "" else s!" · {issues.size} problems"
  let models := if checks.isEmpty then Html.empty else
    html%{<details class="formal" {...attrs}><summary>Model checks ({toString checks.size}){problems}</summary>
      <div class="view">{checks}</div></details>}
  let inputs := if (field s "inputs").isNull then Html.empty else html%{<pre>{(field s "inputs").pretty}</pre>}
  let views := (entries s "views").map fun v =>
    html%{<details><summary>{label (text v "name")} · Before → After</summary><pre>{v.pretty}</pre></details>}
  let detail := evidence "Step" sources ++ models ++ html%{<div data-observation>{inputs}{views}</div>} ++ .ofArray pictures
  let cells := tracks.map fun c =>
    let body := if setup then (opening.map (c.cell · true)).getD .empty else c.cell s false
    html%{<td class="track">{body}</td>}
  html%{<tr id={id} class={if setup then "step setup" else "step"} data-expand>
    <td><span class="route">{sender}</span><span class="step-title">{(text s "text").capitalize}</span></td>
    <td class="response"><span data-response>{response}</span>{notices}</td>{cells}</tr>
    <tr class="expanded" id={id ++ "-detail"}><td colspan={toString (tracks.size+2)}>{detail}</td></tr>}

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
      let links := (entries s "sources").map (b.link ∘ str)
      html%{<li>{text s "text"}{evidence "Step" links}</li>}
    let definitions := html%{<p>{note (text x "description")}</p><ol>{more}</ol>}
    let attrs := if i == 0 then #[("open", "")] else #[]
    html%{<details id={code} class="example" {...attrs}><summary>{serial code}{note (text ex "title")}</summary>
      <div class="inside">{layers table definitions (statement x) "View scenario definition"}{refs}</div></details>}
  if written.isEmpty then builder else builder ++ html%{<div class="box">{written}</div>}

end Reglur.Reader
