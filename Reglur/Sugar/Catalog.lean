import Reglur.Chapters
import Reglur.Laws
import Reglur.Rules
import Reglur.Reading
import Reglur.Reading.Objects
import Reglur.Reading.Steps
import Reglur.Diagram.Svg
import Reglur.Sugar.Actions
import Lean.Widget.TaggedText
import Lean.Data.Lsp.Utf16

namespace Reglur.Sugar

open Lean Meta

initialize illustrations : SimplePersistentEnvExtension (Name × Array Name) (NameMap (Array Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (n, targets) => m.insert n targets
    addImportedFn := fun groups => groups.flatten.foldl (fun m (n, targets) => m.insert n targets) {}
  }

syntax (name := illustrates) &"illustrates" "[" ident,+ "]" : attr

initialize registerBuiltinAttribute {
  name := `illustrates
  descr := "requirements illustrated by this scenario"
  applicationTime := .afterCompilation
  add := fun name stx scope => do
    let `(attr| illustrates [$ids:ident,*]) := stx | throwError "expected requirements"
    let env ← getEnv
    unless scope == .global && (scenarioExt.getState env).any (·.1 == name) do
      throwError "put `illustrates` after `scenario` on a scenario definition"
    if (illustrations.getState env).contains name then throwError "already annotated `{name}`"
    let targets ← ids.getElems.mapM fun id => do
      let target ← Elab.realizeGlobalConstNoOverloadWithInfo id
      unless requirement env target do throwErrorAt id "expected a rule or law"
      return target
    assignAnnotation `illustration name
    modifyEnv (illustrations.addEntry · (name, targets))
}

-- Only positive conclusions. In particular, never search the proof term,
-- hypotheses, negations or disjunctions for occurrences of a requirement.
private partial def conclusions (env : Environment) (type : Expr) : Array Name :=
  match type.consumeMData with
  | .forallE _ _ body _ => conclusions env body
  | .letE _ _ val body _ => conclusions env (body.instantiate1 val)
  | e => Id.run do
    if e.isAppOfArity ``And 2 then return conclusions env e.appFn!.appArg! ++ conclusions env e.appArg!
    if let some name := e.getAppFn.constName? then
      if requirement env name then return #[name]
    return #[]

initialize proofs : SimplePersistentEnvExtension (Name × String) (Array (Name × String)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := Array.flatten }

syntax (name := evidence) &"evidence" str : attr

initialize registerBuiltinAttribute {
  name := `evidence
  descr := "publish a theorem under the requirements it concludes"
  applicationTime := .afterCompilation
  add := fun name stx scope => do
    let `(attr| evidence $title:str) := stx | throwError "expected a proof title"
    let .thmInfo info ← getConstInfo name | throwError "evidence must be a theorem"
    unless scope == .global && !title.getString.trimAscii.isEmpty do
      throwError "give the proof a global title"
    if (proofs.getState (← getEnv)).any (·.1 == name) then
      throwError "`{name}` is already tagged as evidence"
    if (conclusions (← getEnv) info.type).isEmpty then
      throwError "the theorem must conclude a rule or law"
    for axiomName in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "proof depends on `{axiomName}`"
    assignAnnotation `proof name
    modifyEnv (proofs.addEntry · (name, title.getString))
}

private def bounds (b : Domain.Bounds) : Json :=
  Json.mkObj [("min", toJson b.lower), ("max", toJson b.upper)]

private def domainEntry (name : Name) (decl : Domain.Declaration)
    (rules : Array (Name × Reading.Clause)) (views : Array (String × Name)) : MetaM Json := do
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
      ("objectViews", toJson (← Reading.objectProjections name source target views)),
      ("sourceOrder", toJson position),
      ("target", target.toString), ("perSource", bounds left), ("perTarget", bounds right)]
  | .lifecycle field =>
    let state := (← getConstInfo name).type.appArg!.constName!
    let graph ← Domain.checkedGraph name state
    let explanations := graph.transitions.map fun (a,b) => Reading.edgeEvidence rules field a b
    let labels := explanations.map Reading.transitionLabel
    return Json.mkObj [("kind", "lifecycle"), ("entity", field.getPrefix.toString),
      ("field", field.getString!), ("stateType", state.toString), ("initial", graph.initial.getString!),
      ("terminal", toJson (graph.terminal.map Name.getString!)),
      ("explanations", toJson explanations), ("svg", toJson (Diagram.lifecycleSvg graph labels)),
      ("edges", toJson (graph.transitions.map fun (a,b) => [a.getString!, b.getString!]))]
  | _ => return .null

private structure Printed where
  offset : Nat := 0
  refs : Array (Nat × Name) := #[]
  hovers : Array Json := #[]
  docs : NameMap String := {}

-- A tag's local context includes the binders introduced by delaboration.
-- In particular, infer the type of the applied projection, not its generic signature.
private def recordHover (start : Nat) (ctx : LocalContext) (expr : Expr) (decl : Option Name) :
    StateT Printed MetaM Unit := do
  let stop := (← get).offset
  if start == stop then return
  let some type ← liftM (m := MetaM) (withLCtx ctx #[] do
    try
      return some (← ppExpr (← inferType expr)).pretty
    catch _ => return none) | return
  let name := (decl.map Name.toString).getD ""
  let hover := Json.arr #[toJson start, toJson stop, .str name, .str type]
  modify fun s => { s with hovers := s.hovers.push hover }
  if let some n := decl then
    unless (← get).docs.contains n do
      let doc := (← findDocString? (← getEnv) n).getD ""
      let intro := (doc.splitOn "\n\n").head!.trimAscii.toString
      modify fun s => { s with docs := s.docs.insert n intro }

-- Keep the same UTF-16 coordinates for links and hovers. Visit children
-- first so that an inner term wins when two printed ranges coincide.
private partial def references (root : Name) (infos : SubExpr.PosMap Elab.Info)
    (text : Widget.TaggedText (Nat × Nat)) : StateT Printed MetaM Unit := do
  match text with
  | .text s => modify fun p => { p with offset := p.offset + Lean.String.utf16Length s }
  | .append parts => for part in parts do references root infos part
  | .tag (tag, _) body =>
    let start := (← get).offset
    references root infos body
    match infos.get? tag with
    | some (.ofTermInfo term) =>
      let name := term.expr.getAppFn.constName?
      if let some decl := name then
        if root.isPrefixOf decl then
          modify fun s => { s with refs := s.refs.push (s.offset, decl) }
      recordHover start term.lctx term.expr name
    | some (.ofFieldInfo field) =>
      recordHover start field.lctx field.val (some field.projName)
    | _ => pure ()

private def statement (root : Name) (value : Expr) : MetaM (Json × Array Name) := do
  let ⟨fmt, infos⟩ ← withOptions (·.setBool `pp.funBinderTypes true) do
    Meta.ppExprWithInfos value
  -- Break long records at Lean's indentation points before the browser
  -- has to wrap the last field all the way back to the left margin.
  let text := Widget.TaggedText.prettyTagged fmt (w := 88)
  let (_, printed) ← (references root infos text).run {}
  let docs := printed.docs.toList.filterMap fun (n, doc) =>
    if doc.isEmpty then none else some (n.toString, Json.str doc)
  let data := Json.mkObj [("statement", text.stripTags),
    ("hovers", .arr printed.hovers), ("hoverDocs", Json.mkObj docs),
    ("refs", toJson (printed.refs.map fun (pos, decl) => (pos, decl.toString)))]
  return (data, printed.refs.map Prod.snd)

private def claim (root name : Name) (kind title : String) : MetaM (Json × Array Name × Reading.Clauses) := do
  let value := (← getConstInfo name).value?.get!
  let (data, refs) ← statement root value
  let reading ← Reading.describe kind value
  let illustrated := reading.map fun clauses => clauses.map fun c =>
    let rows := if c.decisions.isEmpty then (c.meaning.map (·.responseTable)).getD [] else c.decisions
    (toJson c).setObjVal! "activity" (Reading.activity rows)
  return ((((data.setObjVal! "kind" kind).setObjVal! "title" title).setObjVal!
    "reading" (toJson illustrated)), refs, reading.getD [])

/-- Use the same names and scope as chapter discovery. No source parsing or
second list of requirements. The catalog describes declarations, not coverage. -/
def catalogFor (root : Name) (chapters : List Chapter) (steps : Array TaggedAction)
    (scenarios : Array (Name × String)) (views : Array (String × Name) := #[]) : MetaM Json := do
  let env ← getEnv
  let entry := fun (name : Name) (data : Json) => do
    let owner := (Chapter.ownerOf chapters name).map Name.toString
    let doc := (← findDocString? env name).getD ""
    return (((data.setObjVal! "id" name.toString).setObjVal! "name" name.getString!).setObjVal!
      "chapter" (toJson owner)).setObjVal! "description" doc.trimAscii.toString
  let mut items := #[]
  let mut readings := #[]
  let mut pending := #[]
  for step in steps do
    unless step.isFixture do
      let mut data := Json.mkObj [
        ("kind", step.kind.label), ("title", step.short.getString!), ("template", toJson step.title),
        ("inputs", toJson (step.inputs.map Name.getString!))]
      let handler ← actionHandler step
      data := data.setObjVal! "handler" handler.toString
      if let some value := (← getConstInfo handler).value? then
        let (source, refs) ← statement root value
        data := (data.mergeObj source).mergeObj (← Reading.stepReading value)
        pending := pending ++ refs
      items := items.push (← entry step.declaration data)
  let mut seen : NameSet := {}
  for step in steps do seen := seen.insert step.declaration
  for (name, title) in ruleExt.getState env do
    if root.isPrefixOf name then
      let (data, refs, clauses) ← claim root name "rule" title
      for clause in clauses do readings := readings.push (name, clause)
      items := items.push (← entry name data)
      pending := pending ++ refs
      seen := seen.insert name
  for (name, law) in lawExt.getState env do
    if root.isPrefixOf name then
      let kind := if law.kind == .invariant then "invariant" else "transition"
      let (data, refs, _) ← claim root name kind law.title
      items := items.push (← entry name data)
      pending := pending ++ refs
      seen := seen.insert name
  for (name, title) in proofs.getState env do
    if root.isPrefixOf name then
      let type := (← getConstInfo name).type
      let targets := (conclusions env type).filter (root.isPrefixOf ·)
      if targets.isEmpty then continue
      let (data, refs) ← statement root type
      items := items.push (← entry name (((data.setObjVal! "kind" "proof").setObjVal!
        "title" title).setObjVal! "targets" (toJson (targets.map Name.toString))))
      pending := pending ++ refs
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
    let targets := ((illustrations.getState env).find? name).getD #[]
    for target in targets do
      unless root.isPrefixOf target do throwError "`{name}` illustrates `{target}` outside the book"
    let source ← match (← getConstInfo name).value? with
      | some value => Prod.fst <$> statement root value
      | none => pure (Json.mkObj [])
    items := items.push (← entry name (source.mergeObj (Json.mkObj [("kind", "scenario"), ("title", title),
      ("targets", toJson (targets.map Name.toString))])))
  let mut domain := #[]
  for (name, decl) in Domain.registry.getState env do
    if root.isPrefixOf name then
      let data ← domainEntry name decl readings views
      unless data.isNull do
        let info ← getConstInfo name
        -- For a structure, the constructor type gives the checked field types
        -- without reconstructing a declaration from printed field names.
        let source ← match info with
          | .inductInfo ind => do
            let [ctor] := ind.ctors | pure (Json.mkObj [])
            let (source, _) ← statement root (← getConstInfo ctor).type
            pure (source.setObjVal! "constructorName" ctor.toString)
          | _ => match info.value? with
            | some value => Prod.fst <$> statement root value
            | none => pure (Json.mkObj [])
        domain := domain.push (← entry name (data.mergeObj source))
  return .arr (domain ++ items)

end Reglur.Sugar
