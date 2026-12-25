import Reglur.Sugar.SourceInfo

namespace Reglur.Sugar
open Lean Meta

/-- Use the opening sentence, including when it wraps in the doc comment. -/
def functionSummary (name : Name) : MetaM String := do
  let doc := (← findDocString? (← getEnv) name).getD ""
  let paragraph := (doc.trimAscii.toString.splitOn "\n\n").headD ""
  let line :=
    String.intercalate " " (paragraph.splitToList Char.isWhitespace |>.filter (!·.isEmpty))
  if !line.isEmpty then
    let first := (line.splitOn ". ").headD ""
    return if first == line then line else first ++ "."
  -- Supply summaries for JSON accessors without docstrings.
  match name with
  | ``Json.getObjValD => return "Returns the named JSON field, or null if lookup fails."
  | ``Json.getObjVal? => return "Returns the named JSON field, or an error if lookup fails."
  | ``Json.getObjValAs? =>
    return "Decodes the field as the requested type, using null if lookup fails."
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

-- Modules compiled without Reglur still have Lean's index of global references.
private def moduleUses (mod : Name) : IO (Std.HashMap String (Array (Name × Lsp.Range))) := do
  try
    let index ← Server.Ilean.load ((← findOLean mod).withExtension "ilean")
    unless index.module == mod do
      return {}
    let mut uses := {}
    for (key, info) in index.references do
      let .const _ id := key
        | continue
      for loc in info.usages do
        let some parent := loc.parentDecl?
          | continue
        uses := uses.insert parent ((uses.getD parent #[]).push (id.toName, loc.range))
    return uses
  catch _ =>
    return {}

private def moduleSource (mod : Name) : MetaM (Option ModuleSource) := do
  if mod == (← getMainModule) then return some { file := ← getFileMap }
  -- Lake may pass only the compiled search path to a build. Include the
  -- source root of the module currently assembling the rulebook.
  let mut root := System.FilePath.mk (← getFileName)
  for _ in [0:(← getMainModule).getNumParts] do
    root := root.parent.getD root
  let some file ←
      liftM (m := IO) (do
        try
          let path ← findLean (root :: (← getSrcSearchPath)) mod
          return some (FileMap.ofString (← IO.FS.readFile path).crlfToLf)
        catch _ =>
          return none)
    | return none
  return some { file, uses := ← moduleUses mod }

private def declarationText (src : ModuleSource) (name : Name) (ranges : DeclarationRanges)
    : Option String := do
  let file := src.file
  let selected := ranges.selectionRange
  let ident :=
    String.Pos.Raw.extract file.source (file.ofPosition selected.pos)
      (file.ofPosition selected.endPos)
  -- Synthetic declarations can share the range of the command that made them.
  guard (ident == name.getString! || ident.endsWith ("." ++ name.getString!))
  let range := ranges.range
  let start := file.ofPosition range.pos
  let stop := file.ofPosition range.endPos
  guard (start < stop && file.toPosition stop == range.endPos)
  return String.Pos.Raw.extract file.source start stop

private structure Excerpt where
  src : ModuleSource
  mod : Name
  ranges : DeclarationRanges
  text : String

private abbrev SourceCache := NameMap (Option ModuleSource)

private def excerpt? (name : Name) : StateT SourceCache MetaM (Option Excerpt) := do
  unless name.isStr && (← getEnv).contains name do
    return none
  let some ranges ← findDeclarationRanges? name
    | return none
  let mod := (← findModuleOf? name).getD (← getMainModule)
  unless (← get).contains mod do
    let src ← moduleSource mod
    modify (·.insert mod src)
  let some src := (← get).getD mod none
    | return none
  return (declarationText src name ranges).map fun text => ⟨src, mod, ranges, text⟩

private def previewName? (env : Environment) (root : Name) (term : SourceTerm) : Option Name := do
  if let some name := term.typeName then
    if root.isPrefixOf name then return name
  let decl ← term.declaration
  guard (root.isPrefixOf decl)
  if let some projection := env.getProjectionFnInfo? decl then return projection.ctorName.getPrefix
  let .inductInfo _ ← env.find? decl
    | none
  return decl

private def sourceView (root name : Name) (excerpt : Excerpt) : StateT NameSet MetaM Json := do
  let ⟨src, mod, ranges, source⟩ := excerpt
  let file := src.file
  let range := ranges.range
  let start := file.ofPosition range.pos
  let stop := file.ofPosition range.endPos
  let mut refs := #[]
  let mut hovers := #[]
  let mut typeRefs := []
  let mut docs : NameMap String := {}
  let env ← getEnv
  let mut terms := (sourceTerms.find? env name).getD #[]
  for (decl, loc) in src.uses.getD name.toString #[] do
    let some info := env.find? decl
      | continue
    let range := file.lspRangeToUtf8Range loc
    if terms.any (fun t => t.range == range && t.declaration == some decl) then continue
    terms := terms.push ⟨range, some decl, (← ppExpr info.type).pretty, previewType? info.type⟩
  -- The compiler gives children first. A macro can leave several terms on
  -- the same span; retain the innermost one rather than its expansion.
  let mut seen : Std.HashSet (Nat × Nat) := {}
  for term in terms do
    let ⟨a, b⟩ := term.range
    unless start ≤ a && a < b && b ≤ stop do
      continue
    if seen.contains (a.byteIdx, b.byteIdx) then continue
    seen := seen.insert (a.byteIdx, b.byteIdx)
    let word := String.Pos.Raw.extract file.source a b
    let offset := Lean.String.utf16Length (String.Pos.Raw.extract file.source start a)
    let endOffset := offset + Lean.String.utf16Length word
    let id := (term.declaration.map Name.toString).getD ""
    if let some type := previewName? env root term then
      typeRefs := (toString hovers.size, Json.str type.toString) :: typeRefs
      modify (·.insert type)
    hovers := hovers.push (Json.arr #[toJson offset, toJson endOffset, .str id, .str term.type])
    let some decl@(.str _ short) := term.declaration
      | continue
    unless word == short || word.endsWith ("." ++ short) do
      continue
    refs := refs.push (endOffset, id)
    unless docs.contains decl do
      docs := docs.insert decl (← functionSummary decl)
  let path := String.intercalate "/" (modToFilePath "." mod "lean").components.tail
  return Json.mkObj [
    ("file", path), ("firstLine", toJson range.pos.line), ("statement", source),
    ("typeRefs", Json.mkObj typeRefs),
    ("refs", toJson refs), ("hovers", .arr hovers),
    (
      "hoverDocs",
      Json.mkObj (docs.toList.filterMap fun (n, doc) =>
        if doc.isEmpty then none else some (n.toString, .str doc))
    )
  ]

/--
Capture only published declarations, once per book, while the sources are
available. A standalone report does not read files from the reader's machine.
-/
def attachSourceViews (root : Name) (items : Array Json) : MetaM (Array Json) :=
  StateT.run' (s := ({} : SourceCache)) do
    let mut result := items
    let mut types : NameSet := {}
    let mut published : NameMap Nat := {}
    for item in items, i in [:items.size] do
      if let .ok id := item.getObjValAs? String "id" then published := published.insert id.toName i
      if let .ok fields := item.getObjValAs? (Array Json) "fields" then
        for field in fields do
          if let .ok id := field.getObjValAs? String "typeId" then
            if root.isPrefixOf id.toName then types := types.insert id.toName
      if (item.getObjValD "statement").isNull then continue
      let .ok id := (item.getObjValD "handler").getStr? <|> (item.getObjValD "id").getStr?
        | continue
      let name := id.toName
      let some excerpt ← excerpt? name
        | continue
      let (view, used) ← (sourceView root name excerpt).run types
      types := used
      result := result.set! i (item.setObjVal! "sourceView" view)
    -- Untagged types have no source window of their own. Keep one excerpt per
    -- resolved name, without walking into unrelated definitions in the module.
    for name in types do
      if name.isImplementationDetail || ((← getEnv).getProjectionFnInfo? name).isSome then continue
      if let some i := published.find? name then
        -- A request structure and its handler share one catalog entry. The
        -- source window shows the handler; the type preview shows the request.
        if (items[i]!.getObjValD "handler").isNull then continue
      let some excerpt ← excerpt? name
        | continue
      if let some i := published.find? name then
        result := result.set! i (result[i]!.setObjVal! "preview" excerpt.text)
      else
        result :=
          result.push (Json.mkObj
            [("kind", "type"), ("id", name.toString), ("preview", excerpt.text)])
    return result

end Reglur.Sugar
