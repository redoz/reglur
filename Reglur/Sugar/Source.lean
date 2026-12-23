import Lean

namespace Reglur.Sugar
open Lean Meta

/-- Use the opening sentence, including when it wraps in the doc comment. -/
def functionSummary (name : Name) : MetaM String := do
  let doc := (← findDocString? (← getEnv) name).getD ""
  let paragraph := (doc.trimAscii.toString.splitOn "\n\n").headD ""
  let line := String.intercalate " " (paragraph.splitToList Char.isWhitespace |>.filter (!·.isEmpty))
  if !line.isEmpty then
    let first := (line.splitOn ". ").headD ""
    return if first == line then line else first ++ "."
  -- Lean 4.36 does not document these JSON accessors.
  match name with
  | ``Json.getObjValD => return "Returns the named JSON field, or null if lookup fails."
  | ``Json.getObjVal? => return "Returns the named JSON field, or an error if lookup fails."
  | ``Json.getObjValAs? => return "Decodes the field as the requested type, using null if lookup fails."
  | ``Json.isNull => return "Checks whether the JSON value is null."
  | ``Json.getObj? => return "Reads a JSON object or reports a type error."
  | ``Json.getArr? => return "Reads a JSON array or reports a type error."
  | ``Json.getStr? => return "Reads a JSON string or reports a type error."
  | ``Json.getBool? => return "Reads a JSON Boolean or reports a type error."
  | ``Json.mkObj => return "Builds a JSON object from field names and values."
  | ``Json.compress => return "Writes JSON without extra spaces or line breaks."
  | _ => return ""

private structure ModuleSource where
  file : FileMap
  uses : Std.HashMap String (Array (Name × Lsp.Range)) := {}

-- Only the compiler's cross-reference index can identify a name in the original
-- syntax. Pretty-printer positions refer to a different string.
private def moduleUses (mod : Name) : IO (Std.HashMap String (Array (Name × Lsp.Range))) := do
  try
    let index ← Server.Ilean.load ((← findOLean mod).withExtension "ilean")
    unless index.module == mod do return {}
    let mut uses := {}
    for (key, info) in index.references do
      let .const _ id := key | continue
      for loc in info.usages do
        let some parent := loc.parentDecl? | continue
        uses := uses.insert parent ((uses.getD parent #[]).push (id.toName, loc.range))
    return uses
  catch _ => return {}

private def moduleSource (mod : Name) : MetaM (Option ModuleSource) := do
  if mod == (← getMainModule) then return some { file := ← getFileMap }
  -- Lake may pass only the compiled search path to a build. Include the
  -- source root of the module currently assembling the rulebook.
  let mut root := System.FilePath.mk (← getFileName)
  for _ in [0:(← getMainModule).getNumParts] do
    root := root.parent.getD root
  let some file ← liftM (m := IO) (do
    try
      let path ← findLean (root :: (← getSrcSearchPath)) mod
      return some (FileMap.ofString (← IO.FS.readFile path).crlfToLf)
    catch _ => return none) | return none
  return some { file, uses := ← moduleUses mod }

private def sourceView (src : ModuleSource) (mod name : Name) (ranges : DeclarationRanges) :
    MetaM (Option Json) := do
  let file := src.file
  let selected := ranges.selectionRange
  let ident := String.Pos.Raw.extract file.source (file.ofPosition selected.pos) (file.ofPosition selected.endPos)
  -- Synthetic declarations can share the range of the command that made them.
  unless ident == name.getString! || ident.endsWith ("." ++ name.getString!) do return none
  let range := ranges.range
  let start := file.ofPosition range.pos
  let stop := file.ofPosition range.endPos
  unless start < stop && file.toPosition stop == range.endPos do return none
  let source := String.Pos.Raw.extract file.source start stop
  let mut refs := #[]
  let mut hovers := #[]
  let mut docs : NameMap String := {}
  let mut types : NameMap String := {}
  for (decl, loc) in src.uses.getD name.toString #[] do
    let a := file.lspPosToUtf8Pos loc.start
    let b := file.lspPosToUtf8Pos loc.end
    unless start ≤ a && a < b && b ≤ stop do continue
    let .str _ short := decl | continue
    let some info := (← getEnv).find? decl | continue
    let word := String.Pos.Raw.extract file.source a b
    unless word == short || word.endsWith ("." ++ short) do continue
    let offset := Lean.String.utf16Length (String.Pos.Raw.extract file.source start a)
    let endOffset := offset + Lean.String.utf16Length word
    unless types.contains decl do
      types := types.insert decl (← ppExpr info.type).pretty
      let doc ← functionSummary decl
      if !doc.isEmpty then docs := docs.insert decl doc
    refs := refs.push (endOffset, decl.toString)
    hovers := hovers.push (Json.arr #[toJson offset, toJson endOffset, .str decl.toString, .str (types.getD decl "")])
  let path := String.intercalate "/" (modToFilePath "." mod "lean").components.tail
  return some <| Json.mkObj [("file", path), ("firstLine", toJson range.pos.line), ("statement", source),
    ("refs", toJson refs), ("hovers", .arr hovers),
    ("hoverDocs", Json.mkObj (docs.toList.map fun (n, doc) => (n.toString, .str doc)))]

/-- Capture only published declarations, once per book, while the sources are
available. A standalone report does not read files from the reader's machine. -/
def attachSourceViews (items : Array Json) : MetaM (Array Json) := do
  let mut modules : NameMap (Option ModuleSource) := {}
  let mut result := items
  for item in items, i in [:items.size] do
    if (item.getObjValD "statement").isNull then continue
    let .ok id := (item.getObjValD "handler").getStr? <|> (item.getObjValD "id").getStr? | continue
    let name := id.toName
    unless name.isStr && (← getEnv).contains name do continue
    let some ranges ← findDeclarationRanges? name | continue
    let mod := (← findModuleOf? name).getD (← getMainModule)
    unless modules.contains mod do modules := modules.insert mod (← moduleSource mod)
    let some src := modules.getD mod none | continue
    if let some view ← sourceView src mod name ranges then
      result := result.set! i (item.setObjVal! "sourceView" view)
  return result

end Reglur.Sugar
