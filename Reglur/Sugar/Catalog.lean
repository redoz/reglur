import Reglur.Chapters
import Reglur.Laws
import Reglur.Rules
import Reglur.Reading
import Reglur.Sugar.Registry
import Lean.Widget.TaggedText
import Lean.Data.Lsp.Utf16

namespace Reglur.Sugar

open Lean Meta

private def bounds (b : Domain.Bounds) : Json :=
  Json.mkObj [("min", toJson b.lower), ("max", toJson b.upper)]

private def domainEntry (name : Name) (decl : Domain.Declaration) : MetaM Json := do
  match decl with
  | .entity key =>
    let fields ← (getStructureFields (← getEnv) name).mapM fun field => do
      let projection ← getConstInfo (name ++ field)
      let type ← forallTelescope projection.type fun _ result => do
        return (← ppExpr result).pretty
      return Json.mkObj [("name", field.toString), ("type", type)]
    return Json.mkObj [("kind", "entity"), ("key", key.getString!),
      ("keyLabel", Reading.fieldLabel (← getEnv) key), ("fields", .arr fields)]
  | .relationship source target left right =>
    let used := (← getConstInfo name).getUsedConstantsAsSet
    let fields := getStructureFields (← getEnv) source
    let position := fields.findIdx fun field => used.contains (source ++ field)
    return Json.mkObj [("kind", "relationship"), ("source", source.toString),
      ("sourceOrder", toJson position),
      ("target", target.toString), ("perSource", bounds left), ("perTarget", bounds right)]
  | .lifecycle field =>
    let state := (← getConstInfo name).type.appArg!.constName!
    let graph ← Domain.checkedGraph name state
    return Json.mkObj [("kind", "lifecycle"), ("entity", field.getPrefix.toString),
      ("field", field.getString!), ("stateType", state.toString), ("initial", graph.initial.getString!),
      ("terminal", toJson (graph.terminal.map Name.getString!)),
      ("edges", toJson (graph.transitions.map fun (a,b) => [a.getString!, b.getString!]))]
  | _ => return .null

/-- Keep the end of each printed name or projection in browser string coordinates.
The same spelling can refer to different declarations within one statement. -/
private partial def references (root : Name) (infos : SubExpr.PosMap Elab.Info)
    (text : Widget.TaggedText (Nat × Nat)) : StateM (Nat × Array (Nat × Name)) Unit := do
  match text with
  | .text s => modify fun (pos, refs) => (pos + Lean.String.utf16Length s, refs)
  | .append parts => for part in parts do references root infos part
  | .tag (tag, _) body =>
    references root infos body
    let some (.ofTermInfo term) := infos.get? tag | return
    let some decl := term.expr.getAppFn.constName? | return
    if root.isPrefixOf decl then
      modify fun (pos, refs) => (pos, refs.push (pos, decl))

private def statement (root : Name) (value : Expr) : MetaM (Json × Array Name) := do
  let ⟨fmt, infos⟩ ← Meta.ppExprWithInfos value
  -- Break long records at Lean's indentation points before the browser
  -- has to wrap the last field all the way back to the left margin.
  let text := Widget.TaggedText.prettyTagged fmt (w := 88)
  let (_, (_, refs)) := (references root infos text).run (0, #[])
  let data := Json.mkObj [("statement", text.stripTags),
    ("refs", toJson (refs.map fun (pos, decl) => (pos, decl.toString)))]
  return (data, refs.map Prod.snd)

private def claim (root name : Name) (kind title : String) : MetaM (Json × Array Name) := do
  let value := (← getConstInfo name).value?.get!
  let (data, refs) ← statement root value
  let reading ← Reading.describe kind value
  return ((((data.setObjVal! "kind" kind).setObjVal! "title" title).setObjVal!
    "reading" (toJson reading)), refs)

/-- Use the same names and scope as chapter discovery. No source parsing or
second list of requirements. The catalog describes declarations, not coverage. -/
def catalogFor (root : Name) (chapters : List Chapter) (steps : Array TaggedAction)
    (scenarios : Array (Name × String)) : MetaM Json := do
  let env ← getEnv
  let entry := fun (name : Name) (data : Json) => do
    let owner := (Chapter.ownerOf chapters name).map Name.toString
    let doc := (← findDocString? env name).getD ""
    return (((data.setObjVal! "id" name.toString).setObjVal! "name" name.getString!).setObjVal!
      "chapter" (toJson owner)).setObjVal! "description" doc.trimAscii.toString
  let mut items := #[]
  for (name, decl) in Domain.registry.getState env do
    if root.isPrefixOf name then
      let data ← domainEntry name decl
      unless data.isNull do items := items.push (← entry name data)
  for step in steps do
    unless step.isFixture do
      items := items.push (← entry step.declaration (Json.mkObj [
        ("kind", "action"), ("title", step.short.toString), ("template", toJson step.title),
        ("inputs", toJson (step.inputs.map Name.toString))]))
  let mut pending := #[]
  let mut seen : NameSet := {}
  for step in steps do seen := seen.insert step.declaration
  for (name, title) in ruleExt.getState env do
    if root.isPrefixOf name then
      let (data, refs) ← claim root name "rule" title
      items := items.push (← entry name data)
      pending := pending ++ refs
      seen := seen.insert name
  for (name, law) in lawExt.getState env do
    if root.isPrefixOf name then
      let kind := if law.kind == .invariant then "invariant" else "transition"
      let (data, refs) ← claim root name kind law.title
      items := items.push (← entry name data)
      pending := pending ++ refs
      seen := seen.insert name
  -- Follow only references in the printed terms. Shared and recursive
  -- definitions need a single entry, even when several rules use them.
  while let some name := pending.back? do
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    if name.isImplementationDetail || (env.getProjectionFnInfo? name).isSome ||
       (← getMatcherInfo? name).isSome then continue
    let some (.defnInfo d) := env.find? name | continue
    let (data, refs) ← statement root d.value
    items := items.push ((data.setObjVal! "kind" "definition").setObjVal! "id" name.toString)
    pending := pending ++ refs
  for (name, title) in scenarios do
    items := items.push (← entry name (Json.mkObj [("kind", "scenario"), ("title", title)]))
  return .arr items

end Reglur.Sugar
