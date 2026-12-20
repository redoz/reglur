import Reglur.Runner

namespace Reglur

open Lean

-- Embed the generator's version, not the version of the book that imports it.
private def generatorVersion : String := by
  run_tac
    let metadata := include_str "../lakefile.toml"
    let some version := (metadata.splitOn "\n").findSome? (fun line => do
      let [key, value] := line.splitOn "=" | none
      guard (key.trimAscii == "version".toSlice)
      let [_, version, _] := value.splitOn "\"" | none
      return version)
      | throwError "missing Reglur package version"
    let mut metadata := s!"lean.{Lean.versionString}"
    -- Check for a local repository first: a vendored source tree must not
    -- inherit the enclosing rulebook's revision.
    let file ← IO.FS.realPath (← getFileName)
    if let some root := file.parent.bind (·.parent) then
      if ← (root / ".git").pathExists then
        let git : Array String → IO (Option String) := fun args => do
          try
            let output ← IO.Process.output { cmd := "git", cwd := some root, args }
            return if output.exitCode == 0 then some output.stdout.trimAscii.toString else none
          catch _ => return none
        if let some sha ← git #["rev-parse", "--short=7", "HEAD"] then
          metadata := metadata ++ ".sha." ++ sha
          if let some status ← git #["status", "--porcelain", "--untracked-files=normal"] then
            unless status.isEmpty do metadata := metadata ++ ".dirty"
    Elab.Tactic.closeMainGoal `generatorVersion (toExpr s!"{version}+{metadata}")

variable {Model Action Returned Announced : Type}
variable [BEq Action] [ToJson Action] [ToJson Returned]

/-- Only written examples belong in the reading edition. Once a concurrent
group has several possible histories, don't display one as the prediction. -/
def Rulebook.examples (book : Rulebook Model Action Returned Announced) :
    Except String (List Json) := do
  let vocabulary := (book.vocabulary.bind fun s => (Json.parse s).toOption).getD Json.null
  let actions := (vocabulary.getObjValAs? (List Json) "actions").toOption.getD []
  book.recorded.mapM fun (title, result) => do
    let .ok script := result | throw s!"cannot publish a failing scenario: {title}"
    let mut model := some book.start
    let mut steps := #[]
    for step in script.steps do
      let mut data := Json.mkObj [("text", book.describeStep step),
        ("setup", toJson (step.actions.any book.isFixture))]
      match model, step.actions with
      | some before, [action] =>
        let out := book.perform before action
        model := some out.model
        data := data.setObjVal! "response" (toJson out.returned)
        if vocabulary.getObjValD "returned" == .str "string" then
          data := data.setObjVal! "stringResponse" true
        if !book.isFixture action then
          if let some people := book.participants then
            data := data.setObjVal! "interaction" (Json.mkObj [
              ("system", people.system), ("requester", toJson (people.requester action)),
              ("notifications", toJson (people.notifications out.announced))])
          -- Keep structured inputs available even when the action's title
          -- omits them. Scalar inputs normally appear in the sentence itself.
          if let .obj cases := toJson action then
            if let [(name, .obj args)] := cases.toList then
              let structured := args.toList.filter fun (_, input) =>
                (input.getArr?.isOk || input.getObj?.isOk) &&
                  !(book.title action).any (·.contains input.compress)
              unless structured.isEmpty do
                data := data.setObjVal! "inputs" (Json.mkObj structured)
                if let some action := actions.find? (·.getObjValD "name" == .str name) then
                  let inputs := (action.getObjValAs? (List Json) "inputs").toOption.getD []
                  let strings := inputs.filterMap fun input => do
                    guard ((input.getObjValD "type").getObjValD "list" == .str "string")
                    (input.getObjValAs? String "name").toOption
                  unless strings.isEmpty do
                    data := data.setObjVal! "stringLists" (toJson strings)
          let views := book.observers.filterMap fun observer =>
            if observer.slow && !step.thorough then none else
              some (Json.mkObj [("name", observer.name), ("before", observer.sees before),
                ("after", observer.sees out.model)])
          data := data.setObjVal! "views" (toJson views)
      | _, _ => model := none
      steps := steps.push data
    return Json.mkObj [("title", title), ("steps", .arr steps)]

-- Use the common subset of JavaScript and Typst regular expressions.
-- Match complete spans before individual identifiers; never rewrite the source.
private def inlineCodePattern : String := String.intercalate "|" [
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
  r#"[-−]?\b\d+(?:\.\d+)?(?:[eE][+-]?\d+)?\b"#]

/-- Both editions publish the same declarations, evidence and model replay. -/
def Rulebook.reportData (book : Rulebook Model Action Returned Announced) : Except String Json := do
  let chapters := book.chapters.map fun c =>
    Json.mkObj [("id", c.name.toString), ("title", c.title), ("description", c.description),
      ("parent", toJson (c.parent.map Name.toString))]
  return Json.mkObj [("name", book.name), ("generatorVersion", generatorVersion), ("chapters", toJson chapters),
    ("inlineCodePattern", inlineCodePattern),
    ("catalog", ← Json.parse book.catalog), ("checks", toJson (book.laws.map (·.title))),
    ("checkSources", toJson (book.laws.map fun law => law.source.map Name.toString)),
    ("examples", toJson (← book.examples))]
def Rulebook.report (book : Rulebook Model Action Returned Announced) : Except String String := do
  let data ← book.reportData
  let template := include_str "Report.html"
  return template.replace "<!--RULEBOOK-->" (data.compress.replace "<" "\\u003c")

/-- Quote the JSON a second time for the Typst string literal. The inner JSON
already escapes control characters; only quotes and backslashes need escaping. -/
def Rulebook.typstReport (book : Rulebook Model Action Returned Announced) : Except String String := do
  let data ← book.reportData
  let template := include_str "Report.typ"
  return "#let book = json(bytes(" ++ (toJson data.compress).compress ++ "))\n" ++ template

end Reglur
