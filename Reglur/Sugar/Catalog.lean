import Reglur.Chapters
import Reglur.Laws
import Reglur.Decision
import Reglur.Reading
import Reglur.Reading.Objects
import Reglur.Reading.Steps
import Reglur.Diagram.Svg
import Reglur.Sugar.Actions
import Reglur.Sugar.Scenarios
import Reglur.Sugar.Source
import Lean.Widget.TaggedText
import Lean.Data.Lsp.Utf16

namespace Reglur.Sugar

open Lean Meta

initialize illustrations : SimplePersistentEnvExtension (Name × Array Name) (NameMap (Array Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (n, targets) => m.insert n targets
    addImportedFn := fun groups =>
      groups.flatten.foldl (fun m (n, targets) => m.insert n targets) {}
  }

syntax (name := illustrates) &"illustrates" "[" ident,+ "]" : attr

initialize
  registerBuiltinAttribute {
    name := `illustrates
    descr := "requirements and use cases illustrated by this scenario"
    applicationTime := .afterCompilation
    add := fun name stx scope => do
      let `(attr| illustrates [$ids:ident,*]) := stx
        | throwError "expected requirements"
      let env ← getEnv
      let some story := (scenarioExt.getState env).find? (·.name == name)
        | throwError "put `illustrates` after `scenario` on a scenario definition"
      unless scope == .global do
        throwError "`illustrates` cannot be local or scoped"
      if story.illustrates.isSome then throwError "set `illustrates` in the example"
      if (illustrations.getState env).contains name then throwError "already annotated `{name}`"
      let targets ←
        ids.getElems.mapM fun id => do
          let target ← Elab.realizeGlobalConstNoOverloadWithInfo id
          withRef id <| checkIllustration target
          return target
      assignAnnotation `illustration name
      modifyEnv (illustrations.addEntry · (name, targets))
  }

-- Only positive conclusions. In particular, never search the proof term,
-- hypotheses, negations or disjunctions for occurrences of a requirement.
private partial def conclusions (type : Expr) : Array Expr :=
  match type.consumeMData with
  | .forallE _ _ body _ => conclusions body
  | .letE _ _ val body _ => conclusions (body.instantiate1 val)
  | e =>
    if e.isAppOfArity ``And 2 then
      conclusions e.appFn!.appArg! ++ conclusions e.appArg!
    else
      #[e]

private def requirementName (env : Environment) (claim : Expr) : Option Name :=
  claim.getAppFn.constName?.filter (requirement env)

private partial def decisionRules (env : Environment) (body : Expr) : Option (Array Name) := do
  let e := body.consumeMData
  if e.isAppOfArity ``And 2 then
    return (← decisionRules env e.appFn!.appArg!) ++ (← decisionRules env e.appArg!)
  let .app (.app (.const rule _) input) response := e
    | none
  guard (input == mkBVar 1 && response == mkBVar 0 && (ruleExt.getState env).contains rule)
  return #[rule]

-- If no row applied, all responses would be allowed. To rule that out
-- from uniqueness, the response map needs at least two alternatives.
private def responseEnum (type : Expr) : CoreM Bool := do
  let some name := type.constName?
    | return false
  unless ← isEnumType name do
    return false
  return (← getConstInfoInduct name).ctors.length ≥ 2

-- For every input and response, the rules hold iff response = answer(input).
private def determinedResponse (type : Expr) : CoreM (Option (Array Name)) := do
  let .forallE _ _ body _ := type.consumeMData
    | return none
  let .forallE _ responseType result _ := body.consumeMData
    | return none
  let_expr Iff rules equality := result.consumeMData
    | return none
  let_expr Eq _ response answer := equality
    | return none
  unless response == mkBVar 0 && ! answer.hasLooseBVar 0 do
    return none
  unless ← responseEnum responseType do
    return none
  return decisionRules (← getEnv) rules

private abbrev EdgeProofs := Std.HashMap (Name × Name × Name) (Array Name)

private def provedEdge (claim : Expr) : Option (Name × Name × Name) := do
  let_expr Lifecycle.Allows _ life before after := claim
    | none
  return (← life.constName?, ← before.constName?, ← after.constName?)

structure TaggedProof where
  name : Name
  title : String
  decision : Option (Array Name) := none

initialize proofs : SimplePersistentEnvExtension TaggedProof (Array TaggedProof) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := Array.flatten }

private def recordProof (proof : TaggedProof) (scope : AttributeKind) : CoreM Unit := do
  unless scope == .global && !proof.title.trimAscii.isEmpty do
    throwError "give the proof a global title"
  if (proofs.getState (← getEnv)).any (·.name == proof.name) then
    throwError "`{proof.name}` is already tagged as evidence"
  -- The compiled checks contain unfolded propositions, so also check the
  -- named declarations themselves for dependencies lost through reduction.
  for name in #[proof.name] ++ proof.decision.getD #[] do
    for axiomName in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "proof depends on `{axiomName}`"
  if proof.decision.isSome && isNoncomputable (← getEnv) proof.name then
    throwError "a published decision must be executable"
  assignAnnotation `proof proof.name
  modifyEnv (proofs.addEntry · proof)

syntax (name := evidence) &"evidence" str : attr

initialize
  registerBuiltinAttribute {
    name := `evidence
    descr := "publish a theorem under the requirements it concludes"
    applicationTime := .afterCompilation
    add := fun name stx scope => do
      let `(attr| evidence $title:str) := stx
        | throwError "expected a proof title"
      let .thmInfo info ← getConstInfo name
        | throwError "evidence must be a theorem"
      let env ← getEnv
      unless (conclusions info.type).any (fun c => (requirementName env c).isSome)
          || (← determinedResponse info.type).isSome do
        throwError "the theorem must conclude a rule or law"
      recordProof { name, title := title.getString } scope
  }

-- A Rule's name is just data. Check the proposition passed to `decide` under
-- both binders, so a hand-written check cannot borrow another rule's name.
private def checkedRule? (env : Environment) (entry : Expr) : Option Name := do
  let_expr Rule.mk _ _ key title check := entry
    | none
  let name ← key.name?
  guard (title == toExpr (← (ruleExt.getState env).find? name))
  let .lam i input (.lam a answer body ab) ib := check
    | none
  let_expr Decidable.decide prop _ := body
    | none
  let predicate := Expr.lam i input (.lam a answer prop ab) ib
  guard (← (Kernel.isDefEq env {} predicate (mkConst name)).toOption)
  return name

private def decisionTargets? (env : Environment) (name : Name) : Option (Array Name) := do
  let .defnInfo selection ← env.find? name
    | none
  let_expr Rules.mk _ _ list := selection.value
    | none
  let (_, entries) ← list.listLit?
  let targets ← entries.mapM (checkedRule? env)
  guard (!targets.isEmpty && targets.eraseDups == targets)
  return targets.toArray

syntax (name := decision) &"decision" str : attr

initialize
  registerBuiltinAttribute {
    name := `decision
    descr := "publish a decision under the rules that determine its answer"
    applicationTime := .afterCompilation
    add := fun name stx scope => do
      let `(attr| decision $title:str) := stx
        | throwError "expected a decision title"
      let .defnInfo info ← getConstInfo name
        | throwError "a decision must be a definition"
      let_expr Decision _ _ selection := info.type
        | throwError "a decision must have type `Reglur.Decision rules`"
      unless info.safety == .safe do
        throwError "a decision must be a safe definition"
      let some rules := selection.constName?
        | throwError "a decision needs a named `rules_for%` selection"
      let some targets := decisionTargets? (← getEnv) rules
        | throwError "`{rules}` must check the propositions named by `rules_for%`"
      recordProof { name, title := title.getString, decision := some targets } scope
  }

private def bounds (b : Domain.Bounds) : Json :=
  Json.mkObj [("min", toJson b.lower), ("max", toJson b.upper)]

private def domainEntry
    (name : Name) (decl : Domain.Declaration) (rules : Array (Name × Reading.Clause))
    (edgeProofs : EdgeProofs) (views : Array (String × Name))
    : MetaM Json := do
  match decl with
  | .entity key =>
    let fields ←
      (getStructureFields (← getEnv) name).mapM fun field => do
        let projection ← getConstInfo (name ++ field)
        forallTelescope projection.type fun _ result => do
          return Json.mkObj [
            ("name", field.toString), ("type", (← ppExpr result).pretty),
            ("typeId", toJson ((previewType? result).map Name.toString))
          ]
    return Json.mkObj [
      ("kind", "entity"), ("key", key.getString!),
      ("keyLabel", Reading.fieldLabel (← getEnv) key), ("fields", .arr fields)
    ]
  | .relationship source target left right =>
    let used := (← getConstInfo name).getUsedConstantsAsSet
    let fields := getStructureFields (← getEnv) source
    let position := fields.findIdx fun field => used.contains (source ++ field)
    return Json.mkObj [
      ("kind", "relationship"), ("source", source.toString),
      ("objectViews", toJson (← Reading.objectProjections name source target views)),
      ("sourceOrder", toJson position),
      ("target", target.toString), ("perSource", bounds left), ("perTarget", bounds right)
    ]
  | .lifecycle field =>
    let state := (← getConstInfo name).type.appArg!.constName!
    let graph ← Domain.checkedGraph name state
    let explanations := graph.transitions.map fun (a, b) => Reading.edgeEvidence rules field a b
    let proofs := graph.transitions.map fun (a, b) => edgeProofs.getD (name, a, b) #[]
    let labels :=
      explanations.zipWith
        (fun reasons links =>
          if reasons.isEmpty then
            if let #[proof] := links then { caption := (Reading.words proof).capitalize } else {}
          else
            Reading.transitionLabel reasons)
        proofs
    return Json.mkObj [
      ("kind", "lifecycle"), ("entity", field.getPrefix.toString),
      ("field", field.getString!), ("stateType", state.toString),
      ("initial", graph.initial.getString!),
      ("terminal", toJson (graph.terminal.map Name.getString!)),
      ("explanations", toJson explanations), ("proofs", toJson proofs),
      ("svg", toJson (Diagram.lifecycleSvg graph labels)),
      ("edges", toJson (graph.transitions.map fun (a, b) => [a.getString!, b.getString!]))
    ]
  | _ => return .null

private structure Printed where
  offset : Nat := 0
  refs : Array (Nat × Name) := #[]
  hovers : Array Json := #[]
  docs : NameMap String := {}

-- A tag's local context includes the binders introduced by delaboration.
-- In particular, infer the type of the applied projection, not its generic signature.
private def recordHover (start : Nat) (ctx : LocalContext) (expr : Expr) (decl : Option Name)
    : StateT Printed MetaM Unit := do
  let stop := (← get).offset
  if start == stop then return
  let some type ←
      liftM (m := MetaM)
        (withLCtx ctx #[] do
          try
            return some (← ppExpr (← inferType expr)).pretty
          catch _ =>
            return none)
    | return
  let name := (decl.map Name.toString).getD ""
  let hover := Json.arr #[toJson start, toJson stop, .str name, .str type]
  modify fun s => { s with hovers := s.hovers.push hover }
  if let some n := decl then
    unless (← get).docs.contains n do
      let intro ← functionSummary n
      modify fun s => { s with docs := s.docs.insert n intro }

-- Keep the same UTF-16 coordinates for links and hovers. Visit children
-- first so that an inner term wins when two printed ranges coincide.
private partial def references
    (root : Name) (infos : SubExpr.PosMap Elab.Info) (text : Widget.TaggedText (Nat × Nat))
    : StateT Printed MetaM Unit := do
  match text with
  | .text s => modify fun p => { p with offset := p.offset + Lean.String.utf16Length s }
  | .append parts =>
    for part in parts do
      references root infos part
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
    | some (.ofFieldInfo field) => recordHover start field.lctx field.val (some field.projName)
    | _ => pure ()

private def statement (root : Name) (value : Expr) : MetaM (Json × Array Name) := do
  let ⟨fmt, infos⟩ ← withOptions (·.setBool `pp.funBinderTypes true) do Meta.ppExprWithInfos value
  -- Break long records at Lean's indentation points before the browser
  -- has to wrap the last field all the way back to the left margin.
  let text := Widget.TaggedText.prettyTagged fmt (w := 88)
  let (_, printed) ← (references root infos text).run {}
  let docs :=
    printed.docs.toList.filterMap fun (n, doc) =>
      if doc.isEmpty then none else some (n.toString, Json.str doc)
  let data :=
    Json.mkObj [
      ("statement", text.stripTags),
      ("hovers", .arr printed.hovers), ("hoverDocs", Json.mkObj docs),
      ("refs", toJson (printed.refs.map fun (pos, decl) => (pos, decl.toString)))
    ]
  return (data, printed.refs.map Prod.snd)

private def illustratedClause (clause : Reading.Clause) : Json :=
  let rows :=
    if clause.decisions.isEmpty then
      clause.meaning.map (·.responseTable) |>.getD []
    else
      clause.decisions
  (toJson clause).setObjVal! "activity" (Reading.activity rows)

private def claim (root name : Name) (kind title : String)
    : MetaM (Json × Array Name × Reading.Clauses) := do
  let value := (← getConstInfo name).value?.get!
  let (source, refs) ← statement root value
  let reading ← Reading.describe kind value
  let data :=
    Json.mkObj [
      ("kind", kind),
      ("title", title),
      ("reading", toJson (reading.map (·.map illustratedClause)))
    ]
  return (source.mergeObj data, refs, reading.getD [])

private def catalogEntry (chapters : List Chapter) (name : Name) (data : Json) : MetaM Json := do
  let owner := Chapter.ownerOf chapters name
  let doc := (← findDocString? (← getEnv) name).getD ""
  return data.mergeObj (Json.mkObj [
    ("id", name.toString),
    ("name", name.getString!),
    ("chapter", toJson (owner.map Name.toString)),
    ("description", doc.trimAscii.toString)
  ])

private def stepEntry (root : Name) (step : TaggedAction) : MetaM (Json × Array Name) := do
  let handler ← actionHandler step
  let data :=
    Json.mkObj [
      ("kind", step.kind.label),
      ("title", step.short.getString!),
      ("template", toJson step.title),
      ("inputs", toJson (step.inputs.map Name.getString!)),
      ("handler", handler.toString)
    ]
  let some value := (← getConstInfo handler).value?
    | return (data, #[])
  let (source, refs) ← statement root value
  let reading ← Reading.stepReading value
  return ((data.mergeObj source).mergeObj reading, refs)

private def linkedEvidence (kind title : String) (targets : Array Name) : Json :=
  Json.mkObj [("kind", kind), ("title", title), ("targets", toJson (targets.map Name.toString))]

private def declarationSource (root name : Name) : MetaM Json := do
  let info ← getConstInfo name
  if let .inductInfo type := info then
    let [constructor] := type.ctors
      | return Json.mkObj []
    let (source, _) ← statement root (← getConstInfo constructor).type
    return source.setObjVal! "constructorName" constructor.toString
  let some value := info.value?
    | return Json.mkObj []
  let (source, _) ← statement root value
  return source

private def referencedDefinitions (root : Name) (known : NameSet) (references : Array Name)
    : MetaM (Array Json) := do
  let env ← getEnv
  let mut seen := known
  let mut pending := references
  let mut definitions := #[]
  while let some name := pending.back? do
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    if name.isImplementationDetail || (env.getProjectionFnInfo? name).isSome then continue
    if (← getMatcherInfo? name).isSome then continue
    let some (.defnInfo definition) := env.find? name
      | continue
    let (source, refs) ← statement root definition.value
    let label := Json.mkObj [("kind", "definition"), ("id", name.toString)]
    definitions := definitions.push (source.mergeObj label)
    pending := pending ++ refs
  return definitions

/--
Use the same names and scope as chapter discovery. No source parsing or
second list of requirements. The catalog describes declarations, not coverage.
-/
def catalogFor
    (root : Name) (chapters : List Chapter) (steps : Array TaggedAction)
    (scenarios : Array TaggedScenario)
    (views : Array (String × Name) := #[])
    : MetaM Json := do
  let env ← getEnv
  let entry := catalogEntry chapters
  let mut items := #[]
  let mut readings := #[]
  let mut pending := #[]
  let mut seen : NameSet := {}

  for step in steps do
    seen := seen.insert step.declaration
    if step.isFixture then continue
    let (data, refs) ← stepEntry root step
    items := items.push (← entry step.declaration data)
    pending := pending ++ refs

  let rules := (ruleExt.getState env).toList.map fun (name, title) => (name, "rule", title)
  let laws :=
    (lawExt.getState env).toList.map fun (name, law) =>
      let kind := if law.kind == .invariant then "invariant" else "transition"
      (name, kind, law.title)
  for (name, kind, title) in rules ++ laws do
    unless root.isPrefixOf name do
      continue
    let (data, refs, clauses) ← claim root name kind title
    if kind == "rule" then
      for clause in clauses do
        readings := readings.push (name, clause)
    items := items.push (← entry name data)
    pending := pending ++ refs
    seen := seen.insert name

  let mut edgeProofs : EdgeProofs := {}
  for ⟨name, title, decision⟩ in proofs.getState env do
    unless root.isPrefixOf name do
      continue
    let type := (← getConstInfo name).type
    let claims := conclusions type
    let response ← determinedResponse type
    let all := decision.getD (response.getD (claims.filterMap (requirementName env)))
    let targets := all.filter (root.isPrefixOf ·)
    if decision.isSome && targets.size != all.size then
      throwError "decision `{name}` depends on rules outside the book"
    if targets.isEmpty then continue
    for edge in (claims.filterMap provedEdge).toList.eraseDups do
      edgeProofs := edgeProofs.insert edge ((edgeProofs.getD edge #[]).push name)
    let (source, refs) ← statement root type
    let mut proof := linkedEvidence "proof" title targets
    let mut exhaustive := response.isSome
    if decision.isSome then
      let answer ← whnf type.appFn!.appArg!
      exhaustive ← responseEnum answer
      proof := proof.setObjVal! "decision" true
      proof := proof.setObjVal! "answerType" (← ppExpr answer).pretty
      seen := seen.insert name
    if exhaustive && targets.size == all.size then
      proof := proof.setObjVal! "exhaustive" true
    items := items.push (← entry name (source.mergeObj proof))
    pending := pending ++ refs

  items := items ++ (← referencedDefinitions root seen pending)
  for story in scenarios do
    let name := story.name
    let targets := story.illustrates.getD ((illustrations.getState env).getD name #[])
    for target in targets do
      unless root.isPrefixOf target do
        throwError "`{name}` illustrates `{target}` outside the book"
    let source ← declarationSource root name
    let (claims, goals) := targets.partition (requirement env)
    let scenario := linkedEvidence "scenario" story.title claims
    let scenario := scenario.setObjVal! "goals" (toJson (goals.toList.eraseDups.map Name.toString))
    items := items.push (← entry name (source.mergeObj scenario))

  let registry := Domain.registry.getState env
  let mut snapshots : NameMap (Array String) := {}
  for (name, decl) in registry do
    unless root.isPrefixOf name do
      continue
    let .domain collections := decl
      | continue
    for collection in collections do
      let names := (snapshots.find? collection.entity).getD #[]
      snapshots := snapshots.insert collection.entity (names.push name.toString)
  let mut domain := #[]
  for (name, decl) in registry do
    unless root.isPrefixOf name do
      continue
    let data ← domainEntry name decl readings edgeProofs views
    if data.isNull then continue
    let source ← declarationSource root name
    let data :=
      match snapshots.find? name with
      | some names => data.setObjVal! "snapshots" (toJson names)
      | none => data
    domain := domain.push (← entry name (data.mergeObj source))
  return .arr (← attachSourceViews root (domain ++ items))

end Reglur.Sugar
