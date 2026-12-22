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
    if c.isUpper && out.back.isLower then out := (out.push ' ').push c.toLower
    else out := out.push (if c == '_' then ' ' else c)
  return out

def label (s : String) := (words s).capitalize
def note (s : String) := html%{<span data-note>{s}</span>}
def prose (s : String) := html%{<span data-reading>{s}</span>}

structure Book where
  data : Json
  chapters : Array Json
  codes : Std.HashMap String String
  declarations : Std.HashMap String Json

def Book.items (b : Book) (kind : String) :=
  (entries b.data "catalog").filter (text · "kind" == kind)

def Book.code (b : Book) (x : Json) := b.codes.getD (text x "id") ""

def Book.index (data : Json) : Book := Id.run do
  let all := entries data "chapters"
  let rec tree (fuel : Nat) (parent : Json) : Array Json :=
    match fuel with
    | 0 => #[]
    | n+1 => (all.filter (field · "parent" == parent)).flatMap fun c =>
      #[c] ++ tree n (field c "id")
  let chapters := #[Json.mkObj [("id", .null), ("title", "Across the book")]] ++ tree all.size .null
  let declarations := (entries data "catalog").foldl (fun m x => m.insertIfNew (text x "id") x)
    ({} : Std.HashMap String Json)
  let b : Book := ⟨data, chapters, {}, declarations⟩
  let mut codes := b.codes
  for (tag, list) in [("A", b.items "action"), ("V", b.items "event"), ("R", b.items "rule"),
      ("L", b.items "invariant" ++ b.items "transition"), ("E", b.items "scenario"), ("P", b.items "proof")] do
    let ordered := if tag == "E" || tag == "P" then list else
      chapters.flatMap fun c => list.filter (field · "chapter" == field c "id")
    for (x, i) in ordered.zipIdx 1 do
      if tag == "E" then
        let some ex := (entries data "examples")[i-1]? | continue
        if field ex "title" != field x "title" then continue
      codes := codes.insert (text x "id") (tag ++ num i)
  return { b with codes }

def Book.link (b : Book) (id : String) : Html :=
  match b.codes[id]?, b.declarations[id]? with
  | some code, some x => html%{<a href={"#" ++ code}>{serial code}{note (text x "title")}</a>}
  | _, _ => .empty

def evidence (title : String) (links : Array Html) : Html :=
  if links.all Html.isEmpty then .empty else
    html%{<dl class="evidence"><dt>{title}</dt><dd>{links}</dd></dl>}

def statement (x : Json) : Html :=
  if (text x "statement").isEmpty then .empty else
  let name := if !(field x "handler").isNull then text x "handler" else
    if !(field x "constructorName").isNull then text x "constructorName" else text x "id"
  html%{<div class="lean" data-decl={text x "id"}><code>{name}</code><pre>{text x "statement"}</pre></div>}

/-- Native radio groups keep each item independent, including when scripts are disabled. -/
def layers (code : String) (visual definitions lean : Html) (first := "Definitions") : Html :=
  let parts := [("Visual", visual), ("Definitions", definitions), ("Lean", lean)].filter (!·.2.isEmpty)
  let active := if parts.any (·.1 == first) then first else (parts.head?.map Prod.fst).getD ""
  let controls := parts.map fun (name, _) =>
    let attrs := if name == active then #[("checked", "")] else #[]
    html%{<label><input type="radio" name={"layers-" ++ code} value={name} {...attrs}/>{name}</label>}
  let panels := parts.map fun (name, body) => html%{<div data-layer={name}>{body}</div>}
  html%{<div class="layers"><div class="layer-picker" role="group" aria-label={"Reading layer for " ++ code}>
    {controls}</div>{panels}</div>}

def illustration (x : Json) (description : String) (caption : Html) : Html :=
  let svg := text x "svg"
  let drawing := if svg.isEmpty then Html.empty else
    html%{<div role="img" aria-label={description}>{Html.raw svg}</div>}
  html%{<figure class="illustration">{drawing}<figcaption>{caption}
    <span class={if svg.isEmpty then "" else "alternative"}>{description}</span></figcaption></figure>}

end Reglur.Reader
