import Lean.Data.Html

namespace Reglur.Reader
open Lean

def field (j : Json) (key : String) := j.getObjValD key
def str (j : Json) := j.getStr?.toOption.getD ""
def text (j : Json) (key : String) := str (field j key)
def array (j : Json) := j.getArr?.toOption.getD #[]
def entries (j : Json) (key : String) := array (field j key)
def num (i : Nat) := (if i < 10 then "0" else "") ++ toString i
def serial (code : String) := html%{<span class="serial">{code}</span>}
def words (s : String) : String := Id.run do
  let mut out := ""
  for c in s.toList do
    if c.isUpper && out.back.isLower then
      out := (out.push ' ').push c.toLower
    else
      out := out.push (if c == '_' then ' ' else c)
  return out

def label (s : String) := (words s).capitalize
def note (s : String) := html%{<span data-note>{s}</span>}
def prose (s : String) := html%{<span data-reading>{s}</span>}

structure Book where
  data : Json
  chapters : Array Json
  codes : Std.HashMap String String
  declarations : Std.HashMap String Json
  requirements : Array Json := #[]
  hasAudit : Bool := false

def Book.items (b : Book) (kind : String) :=
  (entries b.data "catalog").filter (text · "kind" == kind)

def Book.code (b : Book) (x : Json) := b.codes.getD (text x "id") ""

def Book.index (data : Json) : Book := Id.run do
  let all := entries data "chapters"
  let rec tree (fuel : Nat) (parent : Json) : Array Json :=
    match fuel with
    | 0 => #[]
    | n + 1 =>
      (all.filter (field · "parent" == parent)).flatMap fun c => #[c] ++ tree n (field c "id")
  let chapters := #[Json.mkObj [("id", .null), ("title", "Across the book")]] ++ tree all.size .null
  let declarations :=
    (entries data "catalog").foldl
      (fun m x => m.insertIfNew (text x "id") x)
      ({} : Std.HashMap String Json)
  let b : Book := { data, chapters, codes := {}, declarations }
  let mut codes := b.codes
  let mut requirements := #[]
  for (tag, list)
      in [
        ("A", b.items "action"), ("E", b.items "event"), ("R", b.items "rule"),
        ("L", b.items "invariant" ++ b.items "transition"), ("S", b.items "scenario"),
        ("P", b.items "proof"), ("U", b.items "useCase")
      ] do
    let ordered :=
      if tag == "S" || tag == "P" || tag == "U" then
        list
      else
        chapters.flatMap fun c => list.filter (field · "chapter" == field c "id")
    if tag == "R" || tag == "L" then requirements := requirements ++ ordered
    for (x, i) in ordered.zipIdx 1 do
      if tag == "S" then
        let some ex := (entries data "examples")[i - 1]?
          | continue
        if field ex "title" != field x "title" then continue
      codes := codes.insert (text x "id") (tag ++ num i)
  return { b with codes, requirements }

def Book.linkTo (b : Book) (file id : String) : Html :=
  match b.codes[id]?, b.declarations[id]? with
  | some code, some x =>
    html%{<a href={file ++ "#" ++ code}>{serial code}{note (text x "title")}</a>}
  | _, _ => .empty

def Book.link (b : Book) := b.linkTo ""

def evidenceList (groups : List (String × Array Html)) : Html :=
  let rows :=
    groups.filterMap fun (title, links) =>
      if links.all Html.isEmpty then none else some html%{<dt>{title}</dt><dd>{links}</dd>}
  if rows.isEmpty then .empty else html%{<dl class="evidence">{rows}</dl>}

def evidence (title : String) (links : Array Html) : Html := evidenceList [(title, links)]

def statement (x : Json) : Html := Id.run do
  if (text x "statement").isEmpty then return .empty
  let name := if (field x "handler").isNull then text x "id" else text x "handler"
  let view := field x "sourceView"
  let some first := (field view "firstLine").getNat?.toOption
    | do
      let title := if (field x "constructorName").isNull then name else text x "constructorName"
      return
        html%{<div class="lean" data-decl={text x "id"}><code>{title}</code><pre>{text x "statement"}</pre></div>}
  let lines := (text view "statement").splitOn "\n"
  let rows :=
    (lines.zipIdx first).map fun (line, i) => html%{<span data-line={toString i}>{line}</span>}
  let source := Html.ofList (rows.intersperse (.text "\n"))
  let path := text view "file"
  let file :=
    match field view "url" with
    | .str url =>
      let range :=
        if lines.length == 1 then s!"line {first}" else s!"lines {first}–{first + lines.length - 1}"
      let title := s!"Open {path}, {range} in a new tab"
      html%{<a href={url} target="_blank" rel="noopener noreferrer" title={title} aria-label={title}>
        {path}<svg viewBox="0 0 16 16" aria-hidden="true"><path d="M6 3H3v10h10v-3M9 2h5v5M14 2 7 9"></path></svg></a>}
    | _ => .text path
  return
    html%{<div class="lean" data-decl={text x "id"}>
    <div class="source-heading"><code>{name}</code><code>{file}</code></div>
    <pre class="source">{source}</pre></div>}

def inspectLean (body : Html) (subject := "") : Html :=
  if body.isEmpty then
    .empty
  else
    let attrs := if subject.isEmpty then #[] else #[("aria-label", "View source for " ++ subject)]
    html%{<details class="formal" data-layer="Lean"><summary {...attrs}>View source</summary>{body}</details>}

def layers (visual definitions lean : Html) (title := "View definition") : Html :=
  let deeper := definitions ++ inspectLean lean
  if visual.isEmpty then
    deeper
  else
    let more :=
      if definitions.isEmpty then
        deeper
      else
        html%{<details class="inspection" data-layer="Definitions"><summary>{title}</summary>{deeper}</details>}
    html%{<div data-layer="Visual">{visual}</div>{more}}

def diagramViewer (id title : String) (drawing : Html) (controls : Html := .empty) : Html :=
  let expand := "Expand " ++ title.decapitalize
  html%{<div id={id} class="map" data-title={title}>
    <header hidden="hidden">{controls}
      <button type="button" class="map-open" title={expand} aria-label={expand} aria-haspopup="dialog">
        <svg viewBox="0 0 24 24" aria-hidden="true"><path d="M4 10V4h6m4 0h6v6m0 4v6h-6m-4 0H4v-6"></path></svg>
      </button>
    </header>
    <div class="map-frame"><div class="map-canvas">{drawing}</div></div>
  </div>}

def illustration (x : Json) (description : String) (caption : Html) : Html :=
  let svg := text x "svg"
  let drawing :=
    if svg.isEmpty then
      Html.empty
    else
      html%{<div role="img" aria-label={description}>{Html.raw svg}</div>}
  let fallback := html%{<div class={if svg.isEmpty then "" else "alternative"}>{description}</div>}
  html%{<figure class="illustration">{drawing}<figcaption>{fallback}{caption}</figcaption></figure>}

end Reglur.Reader
