import Reglur.Hold
import Reglur.Reach
import Reglur.Diagram.UseCases
import Reglur.Diagram.Objects
import Reglur.Diagram.Concepts
import Reglur.Reading.Occurrences
import Reglur.Reading.Source
import Reglur.Html

namespace Reglur

open Lean

-- Embed the generator's version, not the version of the book that imports it.
private def generatorBuild : String × Option String := by
  run_tac
    let metadata := include_str "../lakefile.toml"
    let some version :=
        (metadata.splitOn "\n").findSome? (fun line => do
          let [key, value] := line.splitOn "="
            | none
          guard (key.trimAscii == "version".toSlice)
          let [_, version, _] := value.splitOn "\""
            | none
          return version)
      | throwError "missing Reglur package version"
    let mut metadata := s!"lean.{Lean.versionString}"
    let mut revision : Option String := none
    -- Check for a local repository first: a vendored source tree must not
    -- inherit the enclosing rulebook's revision.
    let file ← IO.FS.realPath (← getFileName)
    if let some root := file.parent.bind (·.parent) then
      if ← (root / ".git").pathExists then
        let git : Array String → IO (Option String) := fun args => do
          try
            let output ← IO.Process.output { cmd := "git", cwd := some root, args }
            return if output.exitCode == 0 then some output.stdout.trimAscii.toString else none
          catch _ =>
            return none
        if let some sha ← git #["rev-parse", "--short=7", "HEAD"] then
          metadata := metadata ++ ".sha." ++ sha
          if let some status ← git #["status", "--porcelain", "--untracked-files=normal"] then
            if status.isEmpty then
              revision ← git #["rev-parse", "HEAD"]
            else
              metadata := metadata ++ ".dirty"
    Elab.Tactic.closeMainGoal `generatorBuild (toExpr (s!"{version}+{metadata}", revision))

/-- Clean commit of the generator, for books shipped in Reglur's own repository. -/
def generatorRevision : Option String := generatorBuild.2

variable {Model Action Returned Announced : Type}
variable [BEq Model] [BEq Action] [ToJson Action] [ToJson Returned] [ToJson Announced]

private def exampleChecks (laws : List Law) (seen : Seen) : List Json :=
  laws.zipIdx.filterMap fun (law, i) => do
    let status ←
      match law.check seen with
      | .ok none => none
      | .ok (some true) => some "kept"
      | .ok (some false) => some "broken"
      | .error _ => some "unreadable"
    return Json.mkObj [("index", toJson i), ("status", status)]

private def interactionData
    (people : Participants Action Announced) (kind : StepKind) (action : Action)
    (notices : List Announced)
    : Json :=
  let requester := if kind == .action then people.requester action else none
  Json.mkObj [
    ("system", people.system), ("kind", kind.label), ("requester", toJson requester),
    ("notifications", toJson (people.notifications notices))
  ]

private def isText (shape : Json) : Bool :=
  shape == .str "string" || shape.getObjValD "option" == .str "string"

private def stringListInputs (actions : List Json) (name : String) : List String := Id.run do
  let some action := actions.find? (·.getObjValD "name" == .str name)
    | return []
  let .ok inputs := action.getObjValAs? (List Json) "inputs"
    | return []
  return inputs.filterMap fun input => do
    guard ((input.getObjValD "type").getObjValD "list" == .str "string")
    (input.getObjValAs? String "name").toOption

private def structuredInputs (actions : List Json) (action : Json) (title : Option String)
    : Json := Id.run do
  let .obj cases := action
    | return Json.mkObj []
  let [(name, .obj args)] := cases.toList
    | return Json.mkObj []
  let inputs :=
    args.toList.filter fun (_, input) =>
      (input.getArr?.isOk || input.getObj?.isOk) && ! title.any (·.contains input.compress)
  if inputs.isEmpty then return Json.mkObj []
  let data := Json.mkObj [("inputs", Json.mkObj inputs)]
  let strings := stringListInputs actions name
  if strings.isEmpty then return data
  return data.setObjVal! "stringLists" (toJson strings)

private def Rulebook.exampleEvidence
    (book : Rulebook Model Action Returned Announced) (step : Step Action) (before after : Model)
    (otherBefore otherAfter : List Model) (returned announced : Json)
    : Json := Id.run do
  let mut views := #[]
  let mut prior := #[]
  let mut following := #[]
  for observer in book.observers do
    let visible := step.thorough || !observer.slow
    if !visible && book.laws.isEmpty then continue
    let old := observer.sees before
    let new := observer.sees after
    prior := prior.push (observer.name, old)
    following := following.push (observer.name, new)
    if visible && otherBefore.all (fun m => observer.sees m == old)
        && otherAfter.all (fun m => observer.sees m == new) then
      views := views.push (Json.mkObj [("name", observer.name), ("before", old), ("after", new)])
  let seen : Seen := {
    action := if step.isTogether then none else step.actions.head?.map toJson
    group := if step.isTogether then step.actions.map toJson else []
    returned
    announced
    before := prior.toList
    after := following.toList
  }
  let data :=
    Json.mkObj [("modelChecks", toJson (exampleChecks book.laws seen)), ("views", .arr views)]
  if step.isTogether || !otherBefore.isEmpty then
    return data.setObjVal! "writtenOrder"
      (Json.mkObj [("response", returned), ("announced", announced)])
  return data

private def Rulebook.stepSummary
    (book : Rulebook Model Action Returned Announced) (step : Step Action)
    : Json :=
  let kind :=
    match step.actions with
    | [action] => (book.stepKind action).label
    | _ => "together"
  let sources :=
    step.actions.filterMap fun action => do
      guard (! book.isFixture action)
      return (← book.stepSource action).toString
  Json.mkObj [
    ("text", book.describeStep step),
    ("sources", toJson sources.eraseDups),
    ("kind", kind),
    ("setup", toJson (step.actions.any book.isFixture))
  ]

/-- Keep the written-order model for law checks and all other possible models for predictions. -/
def Rulebook.examples (book : Rulebook Model Action Returned Announced)
    : Except String (List Json) := do
  let vocabulary := book.vocabularyJson
  let stringResponse := isText (vocabulary.getObjValD "returned")
  let actions := (vocabulary.getObjValAs? (List Json) "actions").toOption.getD []
  book.recorded.mapM fun (title, result) => do
    let .ok script := result
      | throw s!"cannot publish a failing scenario: {title}"
    let mut model := book.start
    let mut alternatives := []
    let mut steps := #[]
    for step in script.steps do
      let mut data := book.stepSummary step
      let before := model
      let prior := alternatives
      match step.actions with
      | [action] =>
        let outcome := book.perform model action
        let others := prior.map (book.perform · action)
        model := outcome.model
        alternatives := (others.map (·.model)).eraseDups.filter (· != model)
        let response := toJson outcome.returned
        let notices := toJson outcome.announced
        let agreed := others.all fun o => toJson o.returned == response
        if agreed then
          data := data.setObjVal! "response" response
          if stringResponse then data := data.setObjVal! "stringResponse" true
        unless book.isFixture action do
          if agreed && others.all (fun o => toJson o.announced == notices) then
            if let some people := book.participants then
              let interaction :=
                interactionData people (book.stepKind action) action outcome.announced
              data := data.setObjVal! "interaction" interaction
          data := data.mergeObj (structuredInputs actions (toJson action) (book.title action))
          data :=
            data.mergeObj (book.exampleEvidence step before model prior alternatives response
              notices)
      | group =>
        let (_, response, notices, after) :=
          book.foresee ⟨before, []⟩ step (List.range group.length)
        model := after
        let mut futures := []
        for start in before :: prior do
          let some outcomes := Scenario.modelsAfter book.perform start group
            | throw s!"{title}: too many possible outcomes of simultaneous requests"
          futures := outcomes.map Prod.fst ++ futures
        alternatives := futures.eraseDups.filter (· != model)
        data :=
          data.mergeObj (book.exampleEvidence step before model prior alternatives response notices)
      steps := steps.push data
    return Json.mkObj [("title", title), ("steps", .arr steps)]

-- Use the common subset of JavaScript and Typst regular expressions.
-- Match complete spans before individual identifiers; never rewrite the source.
private def inlineCodePattern : String :=
  String.intercalate "|" [
    r#"`[^`\n]+`"#,
    r#"@\[[^\]\n]+\]"#,
    r#"\([\p{L}_][\p{L}\p{N}_ ]*:[^()\n]+\)"#,
    r#""(?:[^"\\\n]|\\.)*""#,
    r#"--[a-z][a-z0-9-]*"#,
    r#"\b(?:List|Array|Option|Scenario|Gen|StateM) +(?:[\p{Lu}αβγ][\p{L}\p{N}_]*(?:\.\w+)*|\([^()\n]+\))"#,
    r#"[\p{L}_][\p{L}\p{N}_]*(?:\.[\p{L}_][\p{L}\p{N}_]*)+[?!%]?"#,
    r#"\.[a-z][\w]*"#,
    r#"\b[a-zA-Z][a-zA-Z0-9]*_\w+[?!%]?"#,
    r#"\b(?:[a-z][a-z0-9]*|[A-Z][a-z0-9]+)[A-Z]\w*[?!%]?"#,
    r#"\b(?:Nat|Int|UInt(?:8|16|32|64)|Float|Bool|String|Char|Unit|Prop|BEq|Repr|Decidable|true|false|null)\b"#,
    r#"[-−]?\b\d+(?:\.\d+)?(?:[eE][+-]?\d+)?\b"#
  ]

private def responseCases (vocabulary : Json) : List Json :=
  (do
    let ref ← (vocabulary.getObjValD "returned").getObjValAs? String "ref"
    (vocabulary.getObjValD "types" |>.getObjValD ref).getObjValAs? (List Json)
      "choice").toOption.getD []

private abbrev Publish := StateT Nat (Except String)

-- Reserve siblings together. No branch or later process gets a fresh allowance.
private def reserveChoices (title : String) (budget count : Nat) : Publish Unit := do
  let left ← get
  if count > left then
    throw s!"{title}: report exceeds processBudget ({budget} choices); reduce processDepth or the \
      number of inputs"
  set (left - count)

private def processData
    (book : Rulebook Model Action Returned Announced) (process : Process Model Action Returned)
    (index : Nat)
    : Publish Json := do
  let some people := book.participants
    | throw s!"{process.title}: a process needs participants"
  if book.processDepth == 0 then
    throw s!"{process.title}: a process needs a positive exploration depth"
  -- Reject an oversized menu before comparing its inputs for duplicates.
  let positionAt
      (context : String) (model : Model) (flow : Flow Model Action Returned) (visible : Bool)
      : Publish (Flow.Position Model Action Returned) := do
    let position := flow.position model
    if visible then reserveChoices process.title book.processBudget position.choices.length
    return ← book.validatePosition context position
  let observe := fun m => book.observers.map fun o => (o.name, o.sees m)
  let vocabulary := book.vocabularyJson
  let returned := vocabulary.getObjValD "returned"
  let literal := if isText returned then [("stringResponse", toJson true)] else []
  let rec branches
      (model : Model) (position : Flow.Position Model Action Returned) (remaining : Nat)
      (matchesSoFar : List (Nat × List (Step Action))) (path : String) (steps : List String)
      : Publish (List Json) := do
    match remaining with
    | 0 => return []
    | n + 1 =>
      let mut results := []
      for ⟨label, action, resume⟩ in position.choices, i in [1:position.choices.length + 1] do
        let context := s!"{process.title}, step {book.processDepth - n}: {label}"
        let out := book.perform model action
        let text := book.describeStep (.one action true)
        let seen : Seen := {
          action := some (toJson action)
          returned := toJson out.returned
          announced := toJson out.announced
          before := observe model
          after := observe out.model
        }
        let checks ← book.checkModelStep context text seen
        let matched :=
          matchesSoFar.filterMap fun (i, steps) => do
            let step :: rest := steps
              | none
            guard (step.actions == [action])
            return (i, rest)
        let following ← positionAt context out.model (resume out.returned) (n > 0)
        let id := s!"{path}_{i}"
        let requests := Reach.step vocabulary (toJson action) :: steps
        let draft :=
          if following.canEnd && !vocabulary.isNull then [(
            "draft",
            toJson (Reach.scenario vocabulary s!"{process.title} · {label}" id requests.reverse
              seen.returned)
          )]
          else
            []
        let next ← branches out.model following n matched id requests
        results :=
          Json.mkObj
              (draft ++ literal
                ++ [
                  ("label", toJson label), ("text", toJson text), ("action", toJson action),
                  ("source", toJson ((book.stepSource action).map Name.toString)),
                  ("response", seen.returned),
                  (
                    "interaction",
                    interactionData people (book.stepKind action) action out.announced
                  ),
                  ("checks", toJson checks), ("examples", toJson (matched.map Prod.fst)),
                  ("canEnd", toJson following.canEnd),
                  ("cutoff", toJson (n == 0 && !following.choices.isEmpty)),
                  ("choices", toJson next)
                ])
            :: results
      return results.reverse
  let scripts ←
    book.recorded.zipIdx.mapM fun ((name, result), i) => do
      let .ok script := result
        | throw s!"cannot publish a failing scenario: {name}"
      return (i + 1, script.steps)
  let initial ← positionAt process.title book.start process.flow true
  let choices ← branches book.start initial book.processDepth scripts s!"process{index + 1}" []
  if choices.isEmpty then throw s!"{process.title}: a process needs an initial choice"
  let repeatsInputs :=
    match process.flow with
    | .many (.inputs _) => true
    | _ => false
  return Json.mkObj [
    ("title", process.title), ("depth", toJson book.processDepth),
    ("canEnd", toJson initial.canEnd),
    ("repeatsInputs", toJson repeatsInputs),
    ("responseCases", toJson (responseCases vocabulary)), ("choices", toJson choices)
  ]

open Reader in
private def goalEntries (goals : List UseCase) (catalog : Array Json) (examples : List Json)
    : Array Json := Id.run do
  if goals.isEmpty then return #[]
  let kinds := Std.HashMap.ofArray (catalog.map fun x => (text x "id", text x "kind"))
  let stories := catalog.filter (text · "kind" == "scenario")
  let mut result := #[]
  for goal in goals do
    let mut scenarios := #[]
    let mut sources := #[]
    for story in stories, recording in examples do
      if field story "title" != field recording "title" then continue
      unless (entries story "goals").contains (.str goal.id.toString) do
        continue
      scenarios := scenarios.push (text story "id")
      sources := sources ++ (entries recording "steps").flatMap (entries · "sources")
    let steps := sources.toList.eraseDups
    let ofKind := fun kind => toJson (steps.filter fun id => kinds[str id]? == some kind)
    let links :=
      Json.mkObj
        [("scenarios", toJson scenarios), ("actions", ofKind "action"), ("events", ofKind "event")]
    result := result.push ((Diagram.goalEntry goal).mergeObj links)
  return result

/-- Both editions publish the same declarations, evidence and model replay. -/
def Rulebook.reportData (book : Rulebook Model Action Returned Announced) : Except String Json := do
  let catalog ← (← Json.parse book.catalog).getArr?
  let entries ← catalog.mapM (Reading.linkSource book.sourceLink)
  let notes := book.diagramNotes.map Name.toString
  for id in notes do
    unless entries.any (fun item =>
        item.getObjValD "id" == .str id
          && [.str "entity", .str "relationship"].contains (item.getObjValD "kind")) do
      throw s!"diagramNotes: {id} is not an entity or relationship in this rulebook"
  let examples ← book.examples
  let vocabulary := book.vocabularyJson
  let observers := (vocabulary.getObjValAs? (List Json) "observers").toOption.getD []
  let stringViews :=
    observers.filterMap fun observer => do
      guard (isText (observer.getObjValD "view"))
      (observer.getObjValAs? String "shownAs").toOption
  let formats := Reading.fieldReadings book.fieldFormats entries examples
  let processes ←
    (book.processes.zipIdx.mapM fun (p, i) => processData book p i).run' book.processBudget
  let model ← UseCase.resolve book.useCases entries
  let system := (book.participants.map (·.system)).getD book.name
  let useCases := Diagram.useCases system entries model
  let catalog := Reading.linkDecisions entries ++ goalEntries model.goals entries examples
  let chapters :=
    book.chapters.map fun c =>
      Json.mkObj [
        ("id", c.name.toString), ("title", c.title), ("description", c.description),
        ("parent", toJson (c.parent.map Name.toString))
      ]
  return Json.mkObj [
    ("name", book.name), ("generatorVersion", generatorBuild.1), ("chapters", toJson chapters),
    ("inlineCodePattern", inlineCodePattern),
    ("catalog", .arr catalog), ("useCases", toJson useCases),
    ("useCaseMap", Diagram.UseCases.overview system entries model),
    ("checks", toJson (book.laws.map (·.title))),
    ("checkSources", toJson (book.laws.map fun law => law.source.map Name.toString)),
    ("examples", toJson examples),
    ("occurrences", Reading.stepOccurrences examples book.laws entries),
    ("fieldReadings", toJson formats), ("diagramNotes", toJson notes),
    ("conceptMap", Diagram.Concepts.overview entries),
    ("objects", toJson (Diagram.objectDiagrams entries examples formats)),
    ("responseCases", toJson (responseCases vocabulary)), ("stringViews", toJson stringViews),
    ("processes", toJson processes)
  ]
def Rulebook.report
    (book : Rulebook Model Action Returned Announced) (companion : Option String := none)
    : Except String String := do
  let data ← book.reportData
  return Reader.render data companion

/--
Quote the JSON a second time for the Typst string literal. The inner JSON
already escapes control characters; only quotes and backslashes need escaping.
-/
def Rulebook.typstReport (book : Rulebook Model Action Returned Announced)
    : Except String String := do
  let data ← book.reportData
  let template := include_str "Report.typ"
  return "#let book = json(bytes(" ++ (toJson data.compress).compress ++ "))\n" ++ template

end Reglur
