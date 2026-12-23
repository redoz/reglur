import ReglurSpec.Validation
import ReglurSpec.Vocabulary
import ReglurSpec.Reading

/-! Read back what Reglur made. The definitions of a book, a recording
and a publication live in Rulebooks.lean and know nothing about JSON. -/

namespace ReglurSpec
open Lean Authoring

variable [ToJson Action]

private def request (action : Action) : Except String Recording.Request := do
  if let .str name := toJson action then return ⟨name, []⟩
  let [(name, fields)] := (← (toJson action).getObj?).toList | throw "expected one request"
  return ⟨name, (← fields.getObj?).toList.map fun (k, v) => (k, v.compress)⟩

private def steps (script : List (Reglur.Step Action)) : Except String (List Recording.Step) :=
  script.mapM fun step => return ⟨← step.actions.mapM request, step.thorough⟩

private def readBook (chapters : List Reglur.Chapter) (catalog : Array Json) :
    Except String Authoring.Rulebook := do
  let mut requirements := []
  let mut scenarios := []
  for item in catalog do
    let kind ← item.getObjValAs? String "kind"
    let name ← item.getObjValAs? String "id"
    if kind == "scenario" then
      scenarios := scenarios ++ [ScenarioDefinition.mk name (← item.getObjValAs? String "title")
        (← item.getObjValAs? (List String) "targets")]
    if ["rule", "invariant", "transition"].contains kind then
      let owner ← item.getObjValAs? (Option String) "chapter"
      let category := if kind == "rule" then Kind.rule else if kind == "invariant" then .invariant else .transition
      requirements := Requirement.mk name (← item.getObjValAs? String "title") category
        (owner.map String.toName) :: requirements
  return ⟨Composition.describe chapters, declared_steps% Model, requirements, scenarios⟩

private def readEdition (catalog : Array Json) (vocabulary : Json) (examples : List Json) :
    Except String Publication.Edition := do
  let published (kind : String) (purpose : Purpose) : Except String (List StepDefinition) :=
    (catalog.toList.filter (·.getObjValD "kind" == .str kind)).mapM fun item => do
      return StepDefinition.mk (← item.getObjValAs? String "title")
        (← item.getObjValAs? (List String) "inputs") purpose
  let driver ← (← vocabulary.getObjValAs? (List Json) "actions").mapM fun item => do
    let inputs ← (← item.getObjValAs? (List Json) "inputs").mapM (·.getObjValAs? String "name")
    return StepDefinition.mk (← item.getObjValAs? String "name") inputs
      (if item.getObjValD "fixture" == .bool true then .fixture else .action)
  return ⟨← published "action" .action, ← published "event" .event, driver,
    ← examples.mapM (·.getObjValAs? String "title")⟩

-- Each of our actions has a response condition for every named check. A
-- missing branch would otherwise leave the full rule in the reference only.
private def inspectActionMaps (data : Json) : Except String Unit := do
  let index := Reglur.Reader.Book.index data
  for action in index.items "action" do
    let id ← action.getObjValAs? String "id"
    let occurrence := (data.getObjValD "occurrences").getObjValD id
    let checked ← occurrence.getObjValAs? (List String) "requirements"
    let branches := (Reglur.Reader.actionMap index action).render.splitOn "data-rule=\""
    let shown := (branches.drop 1).map fun branch => (branch.splitOn "\"").headD ""
    let expected := checked.map fun name => (index.codes.getD name "", true)
    unless !checked.isEmpty && (rules_for% [Publication.actionMap]).permits expected shown do
      throw s!"incomplete action map for {id}"

private def statements : Html → List Name
  | .seq nodes => nodes.attach.toList.flatMap fun ⟨node, _⟩ => statements node
  | .element _ attrs children =>
    match attrs.toList.lookup "data-decl" with
    | some id => [id.toName]
    | none => statements children
  | _ => []

private def noteConnection? (children : Html) : Option (Name × Name) := do
  let .seq #[.element _ subject _, .element "details" _ note] := children | none
  let id ← subject.toList.lookup "data-domain"
  let [statement] := statements note | return (id.toName, .anonymous)
  return (id.toName, statement)

-- Check each appearance separately: the same entity can occur in several diagrams.
private def noteConnections : Html → List (Name × Name)
  | .seq nodes => nodes.attach.toList.flatMap fun ⟨node, _⟩ => noteConnections node
  | .element _ _ children =>
    match noteConnection? children with
    | some connection => [connection]
    | none => noteConnections children
  | _ => []

private def inspectDomainNotes (data : Json) : Except String Unit := do
  let index := Reglur.Reader.Book.index data
  let shown := noteConnections (Reglur.Reader.domain index)
  let subjects := shown.map Prod.fst
  for item in index.items "entity" ++ index.items "relationship" do
    let id ← item.getObjValAs? String "id"
    unless subjects.contains id.toName do throw s!"missing domain note for {id}"
  unless (rules_for% [Publication.domainNotes]).permits subjects shown do
    throw "a domain note is attached to the wrong declaration"

-- Compare the published window with the actual protocol declaration. A moved
-- declaration must update the gutter without changing the check.
private def inspectSource (catalog : Array Json) : Except String Unit := do
  let some item := catalog.find? (·.getObjValD "id" == .str (``Protocol.readable).toString)
    | throw "missing readable reply rule"
  let view := item.getObjValD "sourceView"
  let path ← view.getObjValAs? String "file"
  let first ← view.getObjValAs? Nat "firstLine"
  let lines := (← view.getObjValAs? String "statement").splitOn "\n"
  let file := (include_str "Protocol.lean").crlfToLf.splitOn "\n"
  let source := some ("ReglurSpec/Protocol.lean", first, (file.drop (first - 1)).take lines.length)
  let shown := (lines.zipIdx first).map fun (line, i) => (path, i, line)
  unless lines.any (·.startsWith "def readable ") && (rules_for% [Publication.sourceLines]).permits source shown do
    throw "the readable reply rule lost its original source lines"
  let getter := (``Json.getObjValD).toString
  for code in [item, view] do
    let doc ← (code.getObjValD "hoverDocs").getObjValAs? String getter
    unless doc.contains "null" && (← code.getObjValAs? (Array Json) "hovers").any
        (fun range => (range.getArrVal? 2).toOption == some (.str getter)) do
      throw "the JSON lookup lost its explanation"

deriving instance FromJson for Execution.Status

private def inspectRunDiagram (catalog : Array Json) : Except String Unit := do
  let some item := catalog.find? (·.getObjValD "id" == .str (``Execution.progress).toString)
    | throw "missing run lifecycle"
  let svg ← item.getObjValAs? String "svg"
  let shown : Reglur.Lifecycle Execution.Status := {
    initial := ← item.getObjValAs? _ "initial"
    transitions := ← item.getObjValAs? _ "edges"
    terminal := ← item.getObjValAs? _ "terminal" }
  unless (rules_for% [Publication.runDiagram]).permits Execution.progress (some shown) &&
      (svg.splitOn "data-edge=\"").length == shown.transitions.length + 1 &&
      (svg.splitOn "class=\"terminal\"").length == shown.terminal.length + 1 do
    throw "the run status diagram lost a transition or terminal state"

def inspectEdition (actual : Reglur.Rulebook Model Action Response Reglur.Silent) :
    Except String Unit := do
  let data ← actual.reportData
  inspectDomainNotes data
  inspectActionMaps data
  let printRules := rules_for% [Publication.printEdition]
  unless printRules.permits (toJson data.compress).compress [← actual.typstReport] do
    throw "the print edition lost publication data"
  let catalog ← (data.getObjValD "catalog").getArr?
  inspectSource catalog
  inspectRunDiagram catalog
  Publication.English.verify catalog
  let book ← readBook actual.chapters catalog
  unless decide (domain_valid% book []) do throw "duplicate declaration"
  unless decide (namedInputs book) do throw "invalid input name"
  unless decide (knownRequirements book) do throw "unknown requirement"
  unless decide (knownChapters book) do throw "unknown chapter"
  for requirement in book.requirements do
    let input := (book.chapters, requirement.name.toName)
    letI : Decidable (Composition.ownership input requirement.owner) := by
      unfold Composition.ownership
      cases requirement.owner <;> infer_instance
    unless decide (Composition.ownership input requirement.owner) do
      throw s!"incorrect owner for {requirement.name}"
  let some vocabulary := actual.vocabulary | throw "no vocabulary"
  let file ← Json.parse vocabulary
  let edition ← readEdition catalog file (← actual.examples)
  unless Publication.rules.permits book edition do throw "publication disagrees with declarations"
  Protocol.Vocabulary.validate file
  unless actual.scenarios.length == book.scenarios.length do throw "scenario count differs"
  let titles := actual.scripts.map (·.name)
  letI : Decidable (Recording.scriptTitles book.scenarios titles) := by
    unfold Recording.scriptTitles; infer_instance
  unless decide (Recording.scriptTitles book.scenarios titles) do throw "script titles differ"
  let mut scripts := []
  for scenario in book.scenarios, (title, body) in actual.scenarios, (_, result) in actual.recorded do
    let .ok script := result | throw s!"could not record {title}"
    unless title == scenario.title && title == script.name do throw "scenario order differs"
    let recorded : Recording.Script := ⟨scenario.name, ← steps script.steps⟩
    unless Recording.scriptRules.permits book recorded do throw s!"invalid requests in {title}"
    let .ok paths := body actual.perform { model := actual.start } | throw s!"failed expectation in {title}"
    let paths ← paths.mapM fun (_, path) => do
      return Recording.Path.mk (← steps path.steps.toList) true
    unless !paths.isEmpty && Recording.recordingRules.permits paths recorded do
      throw s!"no common script for {title}"
    scripts := recorded :: scripts
  let published : Recording.Edition := ⟨book.scenarios, scripts⟩
  unless decide (Recording.correspondence published) do throw "script correspondence failed"

end ReglurSpec
