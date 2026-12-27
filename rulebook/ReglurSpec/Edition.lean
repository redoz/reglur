import ReglurSpec.Validation
import ReglurSpec.Vocabulary
import ReglurSpec.Reading
import ReglurSpec.Evidence
import ReglurSpec.Commands

/-!
Read back what Reglur made. The definitions of a book, a recording
and a publication live in Rulebooks.lean and know nothing about JSON.
-/

namespace ReglurSpec
open Lean Authoring

variable [ToJson Action]

abbrev Inspections := Std.HashMap Name Nat

private abbrev Inspection := StateT Inspections (Except String)

private def recordInspection (name : Name) : Inspection Unit :=
  modify fun counts => counts.insert name (counts.getD name 0 + 1)

private def checkRules (rules : Reglur.Rules α β) (input : α) (output : β) (problem : String)
    : Inspection Unit := do
  unless rules.permits input output do
    throw problem
  for rule in rules.requirements do
    recordInspection rule.name

private def request (action : Action) : Except String Recording.Request := do
  if let .str name := toJson action then return ⟨name, []⟩
  let [(name, fields)] := (← (toJson action).getObj?).toList
    | throw "expected one request"
  return ⟨name, (← fields.getObj?).toList.map fun (k, v) => (k, v.compress)⟩

private def steps (script : List (Reglur.Step Action)) : Except String (List Recording.Step) :=
  script.mapM fun step => return ⟨← step.actions.mapM request, step.thorough⟩

private def readBook
    (actual : Reglur.Rulebook Model Action Response Reglur.Silent) (catalog : Array Json)
    : Except String Authoring.Rulebook := do
  let mut requirements := []
  let mut scenarios := []
  let mut proofs := []
  for item in catalog do
    let kind ← item.getObjValAs? String "kind"
    let name ← item.getObjValAs? String "id"
    if kind == "proof" then
      proofs := Proof.mk name (← item.getObjValAs? (List String) "targets") :: proofs
    if kind == "scenario" then
      scenarios :=
        scenarios ++ [
          ScenarioDefinition.mk name (← item.getObjValAs? String "title")
            (← item.getObjValAs? (List String) "targets")
        ]
    if ["rule", "invariant", "transition"].contains kind then
      let owner ← item.getObjValAs? (Option String) "chapter"
      let category :=
        if kind == "rule" then
          Kind.rule
        else if kind == "invariant" then
          .invariant
        else
          .transition
      requirements :=
        Requirement.mk name (← item.getObjValAs? String "title") category (owner.map String.toName)
          :: requirements
  return {
    chapters := Composition.describe actual.chapters
    steps := declared_steps% Model
    requirements
    scenarios
    families := actual.families.map fun f => ⟨f.name.toString, f.rows.map Prod.fst, f.tags⟩
    proofs := proofs.reverse
    checks :=
      actual.laws.zipIdx 1
        |>.map fun (law, i) => ⟨s!"C{Reglur.Reader.num i}", law.source.map Name.toString⟩
  }

private def readEdition (catalog : Array Json) (vocabulary : Json) (examples : List Json)
    : Except String Publication.Edition := do
  let published (kind : String) (purpose : Purpose) : Except String (List StepDefinition) :=
    (catalog.toList.filter (·.getObjValD "kind" == .str kind)).mapM fun item => do
      return StepDefinition.mk (← item.getObjValAs? String "title")
        (← item.getObjValAs? (List String) "inputs") purpose
  let driver ←
    (← vocabulary.getObjValAs? (List Json) "actions").mapM fun item => do
      let inputs ← (← item.getObjValAs? (List Json) "inputs").mapM (·.getObjValAs? String "name")
      return StepDefinition.mk (← item.getObjValAs? String "name") inputs
        (if item.getObjValD "fixture" == .bool true then .fixture else .action)
  return ⟨
    ← published "action" .action,
    ← published "event" .event,
    driver,
    ← examples.mapM (·.getObjValAs? String "title")
  ⟩

-- Inspect the semantic nodes before escaping text or adding browser behaviour.
private def elements (tag : String) : Html → List Html
  | .seq nodes => nodes.attach.toList.flatMap fun ⟨node, _⟩ => elements tag node
  | .element name attrs children =>
    (if name == tag then [.element name attrs children] else []) ++ elements tag children
  | _ => []

private def content : Html → String
  | .text s => s
  | .seq nodes => String.join (nodes.attach.toList.map fun ⟨node, _⟩ => content node)
  | .element _ _ children => content children
  | _ => ""

private def inspectSections (book : Reglur.Reader.Book) : Inspection Unit := do
  let (nav, article) := Reglur.Reader.contents book
  let titles ←
    (elements "a" nav).mapM fun link => do
      let [_, title] := elements "span" link
        | throw "missing section number or title in the contents"
      return content title
  let controls :=
    (elements "section" article).filterMap fun node => do
      let .element _ _ (.element "details" attrs (.seq children)) := node
        | none
      guard (children.size > 1 && (attrs.toList.lookup "name").isNone)
      let .element "summary" _ heading ← children[0]?
        | none
      let [title] := elements "h2" heading
        | none
      return (content title, (attrs.toList.lookup "open").isSome)
  checkRules (rules_for% [Publication.sectionDisclosures]) titles controls
    "section headings or initial disclosure states disagree with the contents"

private def proofLinks (book : Reglur.Reader.Book) (panel : Html) : List Name :=
  (elements "a" panel).filterMap fun link => do
    let .element _ attrs _ := link
      | none
    let href ← attrs.toList.lookup "href"
    let proof ← (book.items "proof").find? (fun p => href == "#" ++ book.code p)
    guard ((elements "span" link).any fun label => content label == book.code proof)
    return (Reglur.Reader.text proof "id").toName

private def inspectRequesters (index : Reglur.Reader.Book) (steps : List StepDefinition)
    : Inspection Unit := do
  let declared :=
    steps.map fun step =>
      Publication.Capability.mk step.name (some rulebookAuthor.role) step.purpose
  let shown :=
    (index.items "action").toList.filterMap fun action => do
      let .str role := action.getObjValD "requesterRole"
        | none
      return (role, Reglur.Reader.text action "title")
  checkRules (rules_for% [Publication.useCases]) declared shown
    "incorrect requester for the rulebook author's actions"

private def goalDefinition (goal : Reglur.UseCase) : Publication.Goal where
  includes := goal.includes.map (·.id.toString)
  points := goal.extensionPoints
  contract := {
    intent := goal.intent
    preconditions := goal.preconditions.map Name.toString
    success := goal.success.map Name.toString
    guarantees := goal.guarantees.map Name.toString
    requirements := goal.requirements.map Name.toString
  }

private def illustrations (actual : Reglur.Rulebook Model Action Response Reglur.Silent)
    : Except String (List Publication.Illustration) := do
  let catalog ← (← Json.parse actual.catalog).getArr?
  let stories := catalog.filter (·.getObjValD "kind" == .str "scenario")
  let mut result := #[]
  for story in stories, (_, recording) in actual.recorded do
    let .ok script := recording
      | throw "missing scenario recording"
    let requests := script.steps.flatMap (·.actions)
    let names := fun kind =>
      (requests.filter (actual.stepKind · == kind)).filterMap fun action =>
        (actual.stepSource action).map Name.toString
    result :=
      result.push (Publication.Illustration.mk (← story.getObjValAs? String "id")
        (← story.getObjValAs? (List String) "goals") (names .action) (names .event))
  return result.toList

open Reglur.Reader in
private def inspectUseCaseOverview (index : Book) (intent : Publication.Intent)
    : Inspection Unit := do
  let map := field index.data "useCaseMap"
  let actors ← map.getObjValAs? (Array String) "actors"
  let goals ← map.getObjValAs? (Array String) "goals"
  let svg ← map.getObjValAs? String "svg"
  let overview := useCases index
  let .element "div" attrs _ := overview
    | throw "expected a single use case overview"
  let rendered := overview.render
  unless attrs.toList.lookup "id" == some "use-case-map" && rendered.contains svg
      && (rendered.splitOn "<svg xmlns=").length == 2 do
    throw "expected a single use case overview"
  let codes := goals.toList.map fun id => index.codes.getD id ""
  unless rendered.contains s!"data-goals=\"{String.intercalate " " codes}\"" do
    throw "the diagram must link to the corresponding goals"
  let panels :=
    (elements "div" overview).filterMap fun node => do
      let .element _ attrs _ := node
        | none
      guard (attrs.toList.lookup "class" == some "case-panel")
      attrs.toList.lookup "id"
  for code in codes do
    unless panels.count code == 1 do
      throw s!"expected one preview for {code}"
  let mut marks : List Publication.UseCaseMark := []
  for tag in svg.splitOn "<" do
    unless tag.startsWith "g data-" || tag.startsWith "path data-" do
      continue
    let kind :: indices :: _ := tag.splitOn "\""
      | throw "missing use case endpoints"
    let some ends := (indices.splitOn " ").mapM String.toNat?
      | throw "invalid use case endpoints"
    let mark : Option Publication.UseCaseMark := do
      match kind, ends with
      | "g data-actor=", [i] => return .actor (← actors[i]?)
      | "g data-goal=", [i] => return .goal (← goals[i]?)
      | "path data-pursues=", [i, j] => return .pursues (← actors[i]?) (← goals[j]?)
      | "path data-specializes=", [i, j] => return .specializes (← actors[i]?) (← actors[j]?)
      | "g data-include=", [i, j] => return .includes (← goals[i]?) (← goals[j]?)
      | "g data-extend=", [i, j] => return .extendsAt (← goals[i]?) (← goals[j]?)
      | _, _ => none
    let some mark := mark
      | throw s!"unknown use case element {kind}{indices}"
    marks := mark :: marks
  checkRules (rules_for% [Publication.useCaseOverview]) intent [marks]
    "the use case diagram disagrees with the declarations"

open Reglur.Reader in
private def inspectUseCases
    (index : Book) (roots : List Reglur.UseCase) (book : Authoring.Rulebook)
    (stories : List Publication.Illustration)
    : Inspection Unit := do
  let mut goals := roots
  for _ in [:(index.items "useCase").size] do
    let children := goals.flatMap fun g => g.includes ++ g.extendsAt.map (·.base)
    let next := (goals ++ children).eraseDups
    if next.length == goals.length then break
    goals := next
  let ids := goals.map (·.id.toString)
  let published := (index.items "useCase").toList
  unless published.map (text · "id") == ids && !ids.isEmpty do
    throw "the edition lost a use case or repeated a shared goal"
  let roles := goals.map fun g => (g.id.toString, g.actors.map (·.role))
  let groups ← index.data.getObjValAs? (List Json) "useCases"
  let actors ←
    groups.mapM fun group => do
      return Publication.Actor.mk (← group.getObjValAs? String "role")
        (← group.getObjValAs? (List String) "specializes")
  for actor in [rulebookAuthor, rulebookReader] do
    let some group := groups.find? (·.getObjValD "role" == .str actor.role)
      | throw s!"missing actor {actor.role}"
    let requests ← group.getObjValAs? (List Json) "requests"
    checkRules (rules_for% [Publication.actorGoals])
      (⟨actor.role, actor.specializes.map (·.role)⟩, roles) (requests.map (text · "declaration"))
      s!"wrong goals for {actor.role}"
  let known := book.requirements.map (·.name)
  let definitions := ids.zip (goals.map goalDefinition)
  let mut useCases := []
  for goal in goals, item in published do
    let links ← item.getObjValAs? (List Json) "links"
    let includes := (links.filter (text · "kind" == "include")).map (text · "target")
    let names := item.getObjValAs? (List String)
    let actual : Publication.Goal := {
      includes
      points := ← names "points"
      contract := ⟨
        ← item.getObjValAs? String "intent",
        ← names "preconditions",
        ← names "success",
        ← names "guarantees",
        ← names "requirements"
      ⟩
      examples := ⟨← names "scenarios", ← names "actions", ← names "events"⟩
    }
    let declared := goalDefinition goal
    checkRules (rules_for% [Publication.goalContract]) declared.contract actual.contract
      s!"incorrect contract for {goal.id}"
    checkRules (rules_for% [Publication.goalExamples]) (goal.id.toString, stories) actual.examples
      s!"incorrect scenarios or steps for {goal.id}"
    unless actual.includes == declared.includes && actual.points == declared.points
        && text item "title" == goal.title
        && entries item "actors" == (goal.actors.map fun a => Json.str a.role).toArray do
      throw s!"incorrect behaviour for {goal.id}"
    checkRules (rules_for% [Publication.groundedGoal]) (definitions, known) actual
      s!"ungrounded goal {goal.id}"
    let extensions := links.filter (text · "kind" == "extend")
    let conditions :=
      extensions.map fun link =>
        Publication.Extension.mk (text link "target") (text link "point") (text link "condition")
    let names ← item.getObjValAs? (List String) "actors"
    useCases := Publication.UseCase.mk (text item "id") names actual conditions :: useCases
    unless extensions.length == goal.extendsAt.length do
      throw s!"missing extension for {goal.id}"
    for link in extensions, ext in goal.extendsAt do
      let point := (text link "point", text link "condition")
      unless link.getObjValD "target" == .str ext.base.id.toString
          && point == (ext.point, ext.condition) do
        throw s!"incorrect extension for {goal.id}"
      checkRules (rules_for% [Publication.extensionPoint]) (goalDefinition ext.base) point
        s!"unknown extension point for {goal.id}"
  let actions ←
    (index.items "action").toList.mapM fun item => do
      let id := text item "id"
      let occurrence := (index.data.getObjValD "occurrences").getObjValD id
      return Publication.Action.mk id (text item "title")
        (field item "requesterRole").getStr?.toOption
        (← occurrence.getObjValAs? (List String) "requirements")
  let intent : Publication.Intent := ⟨actors, useCases.reverse, actions⟩
  inspectUseCaseOverview index intent
  unless decide (domain_valid% intent []) && decide (Publication.knownParticipants intent) do
    throw "invalid actor, action or use case identity"
  recordInspection ``Publication.knownParticipants
  checkRules (rules_for% [Publication.actionDeclarations]) book intent
    "action declarations disagree with steps or response rules"

private def commandDecisions := [
  (``Commands.editionDetermined, Commands.publicationRules.requirements.map (·.name)),
  (``Commands.scenarioDetermined, Commands.scenarioRules.requirements.map (·.name)),
  (``Commands.lawDetermined, Commands.lawRules.requirements.map (·.name))
]

private def inspectActionMaps (data : Json) : Inspection Unit := do
  let index := Reglur.Reader.Book.index data
  let decisions :=
    commandDecisions ++ [
      (``Decisions.answer_is_forced, Decisions.rules.requirements.map (·.name)),
      (``Validation.answer_is_forced, Validation.rules.requirements.map (·.name))
    ]
  for action in index.items "action" do
    let id ← action.getObjValAs? String "id"
    let occurrence := (data.getObjValD "occurrences").getObjValD id
    let checked ← occurrence.getObjValAs? (List String) "requirements"
    if checked.isEmpty then throw s!"missing action checks for {id}"
    let diagram := Reglur.Reader.actionMap index action
    let shown :=
      (elements "details" diagram).filterMap fun
        | .element _ attrs _ => attrs.toList.lookup "data-rule"
        | _ => none
    let expected := checked.map fun name => (index.codes.getD name "", true)
    checkRules (rules_for% [Publication.actionMap]) expected shown
      s!"incomplete action map for {id}"
    let .element "figure" _ (.seq parts) := diagram
      | throw s!"missing action map for {id}"
    let some caption@(.element "figcaption" _ _) := parts.back?
      | throw s!"the proof must follow the last branch for {id}"
    let links := proofLinks index caption
    checkRules (rules_for% [Publication.exhaustiveMap]) (checked.map String.toName, decisions) links
      s!"incorrect exhaustiveness evidence for {id}"
    unless (content caption).contains "Proved exhaustive by " && !links.isEmpty do
      throw s!"missing proof of exhaustiveness for {id}"

open Reglur.Reader in
private def inspectDecisions (index : Book) (checks : List Reglur.Law) : Inspection Unit := do
  let declared := checks.filterMap (·.source)
  let published := (entries index.data "checkSources").toList.map (fun x => (str x).toName)
  for (name, requirements) in commandDecisions,
      action in [``Commands.Publish, ``Commands.RunScenario, ``Commands.CheckLaw] do
    let some proof := index.declarations[name.toString]?
      | throw s!"missing decision {name}"
    let targets ← proof.getObjValAs? (List String) "targets"
    let certified := text proof "kind" == "proof" && field proof "decision" == .bool true
    let users ← proof.getObjValAs? (List String) "usedBy"
    let shown :=
      (index.items "action").toList.filterMap fun step =>
        if (proofLinks index (modelDecisions index step)).contains name then
          some (text step "id")
        else
          none
    unless users == shown do
      throw s!"missing action links for {name}"
    checkRules (rules_for% [Decisions.published]) ⟨requirements, true, declared, [action]⟩
      ⟨targets.map String.toName, certified, published, users.map String.toName⟩
      s!"incorrect decision evidence for {name}"

private def inspectEvidence (index : Reglur.Reader.Book) (book : Authoring.Rulebook)
    : Inspection Unit := do
  let illustrated := (book.scenarios.flatMap (·.illustrates)).map String.toName
  let concluded := (book.proofs.flatMap (·.conclusions)).map String.toName
  let checked := (book.checks.filterMap (·.requirement)).map String.toName
  let declarations := index.codes.toList.map Prod.swap
  for requirement in book.requirements do
    let id := requirement.name
    let panel := Reglur.Reader.evidenceFor index id (showMissing := true)
    let targets :=
      (elements "a" panel).filterMap fun
        | .element _ attrs _ => attrs.toList.lookup "href"
        | _ => none
    let has := fun kind => targets.any (·.startsWith ("#" ++ kind))
    let shown :=
      targets.map fun href =>
        let code := (href.dropPrefix "#").toString
        (declarations.lookup code).getD code
    checkRules (rules_for% [evidenceLinks]) (book, requirement) shown
      s!"wrong evidence links for {id}"
    let links : Evidence.Links := ⟨has "S", has "C", has "P"⟩
    unless (elements "dt" panel).map content == Evidence.headings links do
      throw s!"incorrect evidence headings for {id}"
    let sources : Evidence.Sources := ⟨id.toName, illustrated, checked, concluded⟩
    let notice := (content panel).contains "No linked scenario, check or proof."
    checkRules Evidence.rules sources links s!"incorrect evidence for {id}"
    checkRules (rules_for% [Evidence.missingLinks]) links notice
      s!"incorrect evidence notice for {id}"

private def scenarioLayers : Html → List Publication.Layer
  | .seq nodes => nodes.attach.toList.flatMap fun ⟨node, _⟩ => scenarioLayers node
  | .element _ attrs children =>
    let nested := scenarioLayers children
    match attrs.toList.lookup "data-layer" with
    | some "Visual" => .visual :: nested
    | some "Definitions" => .definitions :: nested
    | some "Lean" => .lean :: nested
    | _ => nested
  | _ => []

private def inspectStepReferences (book : Reglur.Reader.Book) (written : List Json)
    : Inspection Unit := do
  let mut steps := #[]
  for (scenario, i) in written.zipIdx 1 do
    for (step, j) in (Reglur.Reader.entries scenario "steps").zipIdx 1 do
      let sources ← step.getObjValAs? (List String) "sources"
      steps := steps.push (Publication.WrittenStep.mk i j sources)
  for item in book.items "action" ++ book.items "event" do
    let id ← item.getObjValAs? String "id"
    let panel := Reglur.Reader.occurrences book item
    let checked :=
      Reglur.Reader.entries ((book.data.getObjValD "occurrences").getObjValD id) "requirements"
    let used := steps.any (·.declarations.contains id)
    checkRules (rules_for% [Publication.stepReferences]) (!checked.isEmpty, used)
      ((elements "dt" panel).map content) s!"incorrect reference headings for {id}"
    let positions :=
      (elements "a" panel).filterMap fun link => do
        let .element _ attrs _ := link
          | none
        let ["#step", i, j] := (← attrs.toList.lookup "href").splitOn "-"
          | none
        return (← i.toNat?, ← j.toNat?)
    checkRules (rules_for% [Publication.occurrences]) (id, steps.toList) positions
      s!"incorrect scenario step links for {id}"

private def inspectNumbers (data : Json) : Inspection Unit := do
  let book := Reglur.Reader.Book.index data
  let scenarios := Reglur.Reader.examples book
  let declarations := elements "details" (Reglur.Reader.grouped book "actions")
  let numbers := fun kind =>
    declarations.filterMap fun node => do
      let .element _ attrs _ := node
        | none
      let id ← attrs.toList.lookup "data-source"
      let item ← book.declarations[id]?
      guard (item.getObjValD "kind" == .str kind)
      attrs.toList.lookup "id"
  let mut ids := #[]
  for node in elements "details" scenarios do
    let .element _ attrs body := node
      | continue
    unless attrs.toList.lookup "class" == some "example" do
      continue
    let some id := attrs.toList.lookup "id"
      | throw "missing scenario number"
    ids := ids.push id
    checkRules (rules_for% [Publication.readingLayers]) ⟨id, true, false, true, .lean⟩
      ((scenarioLayers body).map (·, id)) s!"unexpected scenario disclosures for {id}"
  let written ← data.getObjValAs? (List Json) "examples"
  inspectStepReferences book written
  let counts := ((book.items "action").size, (book.items "event").size, written.length)
  checkRules (rules_for% [Publication.itemNumbers]) counts
    (numbers "action", numbers "event", ids.toList) "incorrect action, event or scenario numbering"
  let rows :=
    (elements "div" scenarios).filterMap fun
      | .element _ attrs children =>
        if attrs.toList.lookup "class" == some "step-heading" then some children else none
      | _ => none
  let steps := written.flatMap fun ex => (Reglur.Reader.entries ex "steps").toList
  unless rows.length == steps.length do
    throw "missing scenario step"
  for row in rows, step in steps do
    let .seq #[links, .element "span" attrs _] := row
      | throw "missing step title"
    unless attrs.toList.lookup "class" == some "step-title" do
      throw "expected numbers before the title"
    let shown :=
      (elements "a" links).filterMap fun
        | .element _ attrs body =>
          some (content body, ((attrs.toList.lookup "href").getD "").dropPrefix "#" |>.toString)
        | _ => none
    let sources ← step.getObjValAs? (List String) "sources"
    let codes := sources.map fun id => book.codes.getD id ""
    checkRules (rules_for% [Publication.stepNumbers]) codes shown
      s!"incorrect step links for {sources}"

private def statements : Html → List Name
  | .seq nodes => nodes.attach.toList.flatMap fun ⟨node, _⟩ => statements node
  | .element _ attrs children =>
    match attrs.toList.lookup "data-decl" with
    | some id => [id.toName]
    | none => statements children
  | _ => []

private def visibleDescription : Html → Option String
  | .seq nodes => nodes.attach.toList.findSome? fun ⟨node, _⟩ => visibleDescription node
  | .element "details" _ _ => none
  | .element "span" attrs (.text s) =>
    if attrs.toList.lookup "data-note" |>.isSome then some s else none
  | .element _ _ children => visibleDescription children
  | _ => none

private def sourcePopover? (subject note : Html) : Option Publication.DomainSource := do
  let buttons := (elements "h4" subject ++ elements "b" subject).flatMap (elements "button")
  let [.element _ attrs _] := buttons
    | none
  let target ← attrs.toList.lookup "popovertarget"
  let panel ←
    (elements "div" note).findSome? fun
      | .element _ props children =>
        if props.toList.lookup "id" == some target
            && props.toList.lookup "popover" == some "auto" then
          some children
        else
          none
      | _ => none
  let [decl] := statements panel
    | none
  return .popover decl

private structure Note where
  subject : Name
  declaration : Name
  visible : Option String
  onDemand : Option String
  source : Option Publication.DomainSource

private def noteConnection? (children : Html) : Option Note := do
  let .seq #[.element _ subject body, .element "div" attrs note] := children
    | none
  guard (attrs.toList.lookup "class" == some "domain-detail")
  let id ← subject.toList.lookup "data-domain"
  let visible := visibleDescription note
  let onDemand :=
    (elements "h4" body ++ elements "b" body).findSome? fun heading =>
      (elements "span" heading).findSome? fun
        | .element _ props _ => props.toList.lookup "data-tip"
        | _ => none
  let [decl] := statements note
    | return ⟨id.toName, .anonymous, visible, onDemand, none⟩
  return ⟨id.toName, decl, visible, onDemand, sourcePopover? body note⟩

private def noteConnections : Html → List Note
  | .seq nodes => nodes.attach.toList.flatMap fun ⟨node, _⟩ => noteConnections node
  | .element _ _ children =>
    match noteConnection? children with
    | some connection => [connection]
    | none => noteConnections children
  | _ => []

private def inspectDomainViews (index : Reglur.Reader.Book) (domain : Html) : Inspection Unit := do
  let map := index.data.getObjValD "conceptMap"
  let declared :=
    ourDomain.relationships.map fun r => Publication.ConceptLink.mk r.source r.name r.target
  let links ← map.getObjValAs? (List Publication.ConceptLink) "links"
  checkRules (rules_for% [Publication.conceptMap]) declared links "incorrect concept map"
  let svg ← map.getObjValAs? String "svg"
  unless (svg.splitOn "<svg ").length == 2 && domain.render.contains svg do
    throw "expected a single domain overview"
  let ids ← map.getObjValAs? (Array String) "entities"
  let mut drawn := []
  for part in (svg.splitOn "data-link=\"").drop 1 do
    let some i := (part.takeWhile Char.isDigit).toString.toNat?
      | throw "missing relationship index"
    let some link := links[i]?
      | throw "unknown relationship index"
    let ends := s!"data-from=\"{ids.idxOf link.source}\" data-to=\"{ids.idxOf link.target}\""
    unless (part.takeWhile (· != '>')).toString.contains ends do
      throw s!"incorrect endpoints for {link.relationship}"
    drawn := link :: drawn
  checkRules (rules_for% [Publication.conceptMap]) declared drawn "incorrect compact arrows"
  let compact ←
    ((svg.splitOn "data-concept=\"").drop 1).mapM fun part => do
      let some i := (part.takeWhile Char.isDigit).toString.toNat?
        | throw "missing entity index"
      let some id := ids[i]?
        | throw "unknown entity index"
      return (id, [])
  let mut full := []
  let mut arrows := []
  for el in elements "div" domain do
    let .element _ attrs children := el
      | continue
    if attrs.toList.lookup "class" == some "node" then
      let some id := attrs.toList.lookup "data-domain"
        | throw "missing entity identity"
      let declared := (Reglur.Reader.entries (index.declarations.getD id .null) "snapshots").toList
      let memberships :=
        (elements "span" children).filterMap fun
          | .element _ props _ => props.toList.lookup "data-snapshot"
          | _ => none
      checkRules (rules_for% [Publication.memberships]) (declared.map Reglur.Reader.str) memberships
        s!"incorrect snapshot membership for {id}"
      let fields :=
        (elements "div" children).filterMap fun
          | .element _ props _ => props.toList.lookup "data-domain"
          | _ => none
      full := (id, fields) :: full
    if attrs.toList.lookup "class" == some "association" then
      let some source := attrs.toList.lookup "data-from"
        | throw "missing source"
      let some target := attrs.toList.lookup "data-to"
        | throw "missing target"
      let some note := noteConnection? children
        | throw "missing relationship"
      arrows := Publication.ConceptLink.mk source note.subject.toString target :: arrows
      let some relationship := ourDomain.relationships.find? (·.name == note.subject.toString)
        | throw s!"unknown relationship {note.subject}"
      let ends :=
        (elements "small" children).filterMap fun
          | .element _ props (.text label) => (props.toList.lookup "data-end").map (·, label)
          | _ => none
      let [("source", left), ("target", right)] := ends
        | throw s!"missing cardinality for {note.subject}"
      checkRules (rules_for% [Publication.associationEnds]) relationship (left, right)
        s!"wrong association ends for {note.subject}"
  let entities := ourDomain.entities.map fun e => (e.name, e.fields.map (e.name ++ "." ++ ·))
  checkRules (rules_for% [Publication.domainViews]) entities (compact, full)
    "incorrect domain entities or fields"
  checkRules (rules_for% [Publication.conceptMap]) declared arrows
    "incorrect full domain relationships"

private def inspectDomainNotes (data : Json) (selected : List Name) : Inspection Unit := do
  let index := Reglur.Reader.Book.index data
  let domain := Reglur.Reader.domain index
  inspectDomainViews index domain
  let shown := noteConnections domain
  let subjects := shown.map (·.subject)
  for item in index.items "entity" ++ index.items "relationship" do
    let id ← item.getObjValAs? String "id"
    unless subjects.contains id.toName do
      throw s!"missing domain declaration for {id}"
  checkRules (rules_for% [Publication.domainNotes]) subjects
    (shown.map fun n => (n.subject, n.declaration))
    "a domain note or source icon is attached to the wrong declaration"
  for ⟨id, decl, visible, onDemand, source⟩ in shown do
    checkRules (rules_for% [Publication.domainSource]) (false, some decl) source
      s!"incorrect domain source for {id}"
    let some item := index.declarations[id.toString]?
      | throw s!"missing declaration for {id}"
    checkRules (rules_for% [Publication.visibleNote])
      (selected.contains id, ← item.getObjValAs? String "description") (visible, onDemand)
      s!"incorrect diagram note or on-demand definition for {id}"
  let rows :=
    (elements "div" domain).filterMap fun
      | .element _ attrs _ => do
        let field ← attrs.toList.lookup "data-domain"
        guard (attrs.toList.lookup "tabindex" == some "0")
        return (field, ← attrs.toList.lookup "data-preview")
      | _ => none
  for (field, type)
      in [
        (``Authoring.Requirement.kind, some ``Authoring.Kind),
        (``RelationshipDefinition.source, none)
      ] do
    let preview := rows.lookup field.toString
    checkRules (rules_for% [Publication.typePreview])
      (type.map Name.toString, some field.getPrefix.toString) preview s!"wrong preview for {field}"
    let some item := index.declarations[preview.getD ""]?
      | throw s!"missing preview for {field}"
    let .ok code :=
        item.getObjValAs? String "preview"
          <|> (item.getObjValD "sourceView").getObjValAs? String "statement"
      | throw s!"missing declaration for {field}"
    let source := if type.isSome then include_str "Rulebooks.lean" else include_str "Domain.lean"
    unless !code.isEmpty && source.crlfToLf.contains code do
      throw s!"incorrect declaration for {field}"

-- Compare the published window with the actual protocol declaration. A moved
-- declaration must update the gutter without changing the check.
private def inspectSource (catalog : Array Json) : Inspection Unit := do
  let some item := catalog.find? (·.getObjValD "id" == .str (``Protocol.readable).toString)
    | throw "missing readable reply rule"
  let view := item.getObjValD "sourceView"
  let path ← view.getObjValAs? String "file"
  let first ← view.getObjValAs? Nat "firstLine"
  let lines := (← view.getObjValAs? String "statement").splitOn "\n"
  let file := (include_str "Protocol.lean").crlfToLf.splitOn "\n"
  let source := some ("ReglurSpec/Protocol.lean", first, (file.drop (first - 1)).take lines.length)
  let shown := (lines.zipIdx first).map fun (line, i) => (path, i, line)
  unless lines.any (·.startsWith "def readable ") do
    throw "missing readable declaration"
  checkRules (rules_for% [Publication.sourceLines]) source shown
    "the readable reply rule lost its original source lines"
  let window := Reglur.Reader.inspectLean (Reglur.Reader.statement item)
  let last := first + lines.length - 1
  let expected :=
    Reglur.generatorRevision.map fun rev =>
      s!"https://github.com/redoz/reglur/blob/{rev}/rulebook/ReglurSpec/Protocol.lean#L{first}-L\
        {last}"
  let links :=
    (elements "a" window).filterMap fun a => do
      let .element _ attrs _ := a
        | none
      return (content a, first, last, ← attrs.toList.lookup "href")
  checkRules (rules_for% [Publication.sourceLink]) (source, expected) links
    "the readable reply file link lost its source range"
  let original ← view.getObjValAs? String "statement"
  let checked ← item.getObjValAs? String "statement"
  unless (elements "summary" window).map content == ["View source"] do
    throw "expected a single source window"
  checkRules (rules_for% [Publication.leanSource]) (some original, checked)
    ((elements "pre" window).map content) "expected the original declaration"
  let hovers ← view.getObjValAs? (Array Json) "hovers"
  for (before, word, type)
      in [
        ("(", "reply", "Json"), ("let ", "body", "Json"),
        ("let ", "views", "Option (List Json)"), ("(", "notices.isNull", "Bool")
      ] do
    let offset := Lean.String.utf16Length (((original.splitOn (before ++ word)).headD "") ++ before)
    let stop := offset + Lean.String.utf16Length word
    unless hovers.any (fun h =>
        match h with
        | .arr #[a, b, _, .str ty] => a == toJson offset && b == toJson stop && ty == type
        | _ => false) do
      throw s!"missing inferred type for {word}"
  let getter := (``Json.getObjValD).toString
  for code in [item, view] do
    let doc ← (code.getObjValD "hoverDocs").getObjValAs? String getter
    unless doc.contains "null" && (← code.getObjValAs? (Array Json) "hovers").any
        (fun range => (range.getArrVal? 2).toOption == some (.str getter)) do
      throw "the JSON lookup lost its explanation"

deriving instance FromJson for Execution.Status

private def inspectRunDiagram (book : Reglur.Reader.Book) : Inspection Unit := do
  let some item := book.declarations[(``Execution.progress).toString]?
    | throw "missing run lifecycle"
  let svg ← item.getObjValAs? String "svg"
  let shown : Reglur.Lifecycle Execution.Status := {
    initial := ← item.getObjValAs? _ "initial"
    transitions := ← item.getObjValAs? _ "edges"
    terminal := ← item.getObjValAs? _ "terminal"
  }
  checkRules (rules_for% [Publication.runDiagram]) Execution.progress (some shown)
    "the run status diagram differs from its lifecycle"
  unless (svg.splitOn "data-edge=\"").length == shown.transitions.length + 1
      && (svg.splitOn "class=\"terminal\"").length == shown.terminal.length + 1 do
    throw "the run status diagram lost a transition or terminal state"
  let claims : List (Name × Publication.LifecycleEdge) := [
    (
      ``Execution.replayStarts,
      ⟨``Execution.progress, ``Execution.Status.waiting, ``Execution.Status.running⟩
    ),
    (
      ``Commands.scriptSkipped,
      ⟨``Execution.progress, ``Execution.Status.waiting, ``Execution.Status.notRun⟩
    ),
    (
      ``Execution.allStepsAgree,
      ⟨``Execution.progress, ``Execution.Status.running, ``Execution.Status.passed⟩
    ),
    (
      ``Execution.disagreement,
      ⟨``Execution.progress, ``Execution.Status.running, ``Execution.Status.failed⟩
    ),
    (
      ``Execution.interrupted,
      ⟨``Execution.progress, ``Execution.Status.running, ``Execution.Status.cutShort⟩
    )
  ]
  let edges ← item.getObjValAs? (List (String × String)) "edges"
  let drawing := Reglur.Reader.lifecycle book item 1
  unless scenarioLayers drawing == [.visual, .lean] do
    throw "unexpected run diagram disclosures"
  let panels :=
    (elements "details" drawing).filter fun
      | .element _ attrs _ => attrs.toList.lookup "class" == some "edge-info"
      | _ => false
  unless edges.length == panels.length do
    throw "missing transition explanations"
  for (before, after) in edges, panel in panels do
    let edge :=
      Publication.LifecycleEdge.mk ``Execution.progress (``Execution.Status ++ before.toName)
        (``Execution.Status ++ after.toName)
    let links := proofLinks book panel
    checkRules (rules_for% [Publication.transitionProofs]) (edge, claims) links
      s!"incorrect proofs for {before} → {after}"
    for proof in links do
      let caption := (Reglur.Reading.words proof).capitalize
      unless svg.contains s!">{caption}</text>" do
        throw s!"missing run diagram caption: {caption}"

private def inspectSelection
    (actual : Reglur.Rulebook Model Action Response Reglur.Silent)
    (scenarios : List ScenarioDefinition)
    : Inspection Unit := do
  let candidates :=
    scenarios.zipIdx 1
      |>.map fun (scenario, position) => Commands.Candidate.mk position (some scenario.name) none []
  let names := scenarios.map (·.name)
  let requested := (names.take 2).reverse ++ names.take 1
  let selection : Reglur.Selection := { scenarios := requested }
  let input : Commands.CaseSelection := { cases := candidates, declarations := requested }
  for mode in [Reglur.Mode.compare, .laws, .both] do
    let plan ← actual.plan { selection with mode := some mode }
    checkRules (rules_for% [Commands.casePositions]) input (plan.cases.map (·.position))
      "case selection changed the order or repeated a declaration"
  for driver in [false, true] do
    let baseline ← actual.searchBaseline selection false driver
    checkRules (rules_for% [Commands.casePositions]) input (baseline.map (·.position))
      "search baseline disagrees with case selection"

private def inspectReplay (actual : Reglur.Rulebook Model Action Response Reglur.Silent)
    : Inspection Unit := do
  let item :: _ := (← actual.plan).cases
    | throw "no script to replay"
  let original : Evidence.Implementation := ⟨some "r1", some "dependencies"⟩
  let edition := fun (i : Evidence.Implementation) => {
    vocabulary := actual.fingerprint
    book := "book"
    driver := some "launcher"
    implementation? := some ⟨i.revision, i.dependencyDigest⟩
    : Reglur.Edition
  }
  let file ←
    Reglur.Replay.save (edition original) .compare [] item actual.isFixture
      ⟨"original", #[], .passed⟩
  let saved := ((file.getObjValD "recording").getObjValD "edition").getObjValD "implementation"
  let observed : Evidence.Implementation :=
    ⟨← saved.getObjValAs? String "revision", ← saved.getObjValAs? String "dependencyDigest"⟩
  checkRules (rules_for% [Evidence.implementationIdentity]) original observed
    "the recording lost the identity of the system under test"
  for current
      in [
        original, { original with revision := some "r2" },
        { original with dependencyDigest := none },
        { original with dependencyDigest := some "changed" }
      ] do
    for regression in [false, true] do
      let accepted := (Reglur.Replay.load actual (edition current) file regression).isOk
      checkRules (rules_for% [Evidence.compatibleEdition])
        ⟨original, current, true, true, regression⟩ accepted
        "incorrect replay decision after an implementation change"

private def checkEdition (actual : Reglur.Rulebook Model Action Response Reglur.Silent)
    : Inspection Unit := do
  let data ← actual.reportData
  let index := Reglur.Reader.Book.index data
  inspectSections index
  inspectDomainNotes data actual.diagramNotes
  inspectNumbers data
  for file in [none, some "index.pdf"] do
    let links :=
      (elements "a" (Reglur.Reader.pdfLink file)).filterMap fun
        | .element _ attrs _ =>
          (attrs.toList.lookup "href").map fun href => (href.dropPrefix "./").toString
        | _ => none
    checkRules (rules_for% [Publication.pdfLink]) file links "incorrect link to the print edition"
  inspectActionMaps data
  inspectDecisions index actual.laws
  checkRules (rules_for% [Publication.printEdition]) (toJson data.compress).compress
    [← actual.typstReport] "the print edition lost publication data"
  let catalog ← (data.getObjValD "catalog").getArr?
  inspectSource catalog
  inspectRunDiagram index
  Publication.English.verify catalog
  recordInspection ``Publication.English.concise
  recordInspection ``Publication.English.priority
  let book ← readBook actual catalog
  inspectEvidence index book
  inspectRequesters index book.steps
  inspectUseCases index actual.useCases book (← illustrations actual)
  unless decide (domain_valid% book []) do
    throw "duplicate declaration"
  unless decide (namedInputs book) do
    throw "invalid input name"
  recordInspection ``namedInputs
  unless decide (knownRequirements book) do
    throw "unknown requirement"
  recordInspection ``knownRequirements
  unless decide (evidenceTargets book) do
    throw "proof or check outside the book"
  recordInspection ``evidenceTargets
  unless decide (knownChapters book) do
    throw "unknown chapter"
  recordInspection ``knownChapters
  for requirement in book.requirements do
    let input := (book.chapters, requirement.name.toName)
    letI : Decidable (Composition.ownership input requirement.owner) := by
      unfold Composition.ownership
      cases requirement.owner <;> infer_instance
    unless decide (Composition.ownership input requirement.owner) do
      throw s!"incorrect owner for {requirement.name}"
    recordInspection ``Composition.ownership
  let some vocabulary := actual.vocabulary
    | throw "no vocabulary"
  let file ← Json.parse vocabulary
  let edition ← readEdition catalog file (← actual.examples)
  checkRules Publication.rules book edition "publication disagrees with declarations"
  inspectSelection actual book.scenarios
  inspectReplay actual
  Protocol.Vocabulary.validate file
  recordInspection ``Protocol.Vocabulary.header
  recordInspection ``Protocol.Vocabulary.definitions
  recordInspection ``Protocol.Vocabulary.interfaceShape
  unless actual.scenarios.length == book.scenarios.length do
    throw "scenario count differs"
  let titles := actual.scripts.map (·.name)
  checkRules (rules_for% [Recording.scriptTitles]) book.scenarios titles "script titles differ"
  let mut scripts := []
  for scenario in book.scenarios, (title, body) in actual.scenarios,
      (_, result) in actual.recorded do
    let .ok script := result
      | throw s!"could not record {title}"
    unless title == scenario.title && title == script.name do
      throw "scenario order differs"
    let recorded : Recording.Script := ⟨scenario.name, ← steps script.steps⟩
    checkRules Recording.scriptRules book recorded s!"invalid requests in {title}"
    let .ok paths := body actual.perform { model := actual.start }
      | throw s!"failed expectation in {title}"
    let paths ←
      paths.mapM fun (_, path) => do return Recording.Path.mk (← steps path.steps.toList) true
    if paths.isEmpty then throw s!"no common script for {title}"
    checkRules Recording.recordingRules paths recorded s!"no common script for {title}"
    scripts := recorded :: scripts
  let published : Recording.Edition := ⟨book.scenarios, scripts⟩
  unless decide (Recording.correspondence published) do
    throw "script correspondence failed"
  recordInspection ``Recording.correspondence

def inspectEdition (actual : Reglur.Rulebook Model Action Response Reglur.Silent)
    : Except String Inspections := do
  return (← (checkEdition actual).run {}).2

end ReglurSpec
