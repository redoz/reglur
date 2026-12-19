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
    Elab.Tactic.closeMainGoal `generatorVersion (toExpr s!"{version}+lean.{Lean.versionString}")

variable {Model Action Returned Announced : Type}
variable [BEq Action] [ToJson Action] [ToJson Returned]

/-- Only written examples belong in the reading edition. Once a concurrent
group has several possible histories, don't display one as the prediction. -/
private def Rulebook.examples (book : Rulebook Model Action Returned Announced) :
    Except String (List Json) :=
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
        if !book.isFixture action then
          let views := book.observers.filterMap fun observer =>
            if observer.slow && !step.thorough then none else
              some (Json.mkObj [("name", observer.name), ("before", observer.sees before),
                ("after", observer.sees out.model)])
          data := data.setObjVal! "views" (toJson views)
      | _, _ => model := none
      steps := steps.push data
    return Json.mkObj [("title", title), ("steps", .arr steps)]

/-- All author-supplied data travels as JSON, never as HTML or JavaScript. -/
def Rulebook.report (book : Rulebook Model Action Returned Announced) : Except String String := do
  let chapters := book.chapters.map fun c =>
    Json.mkObj [("id", c.name.toString), ("title", c.title), ("description", c.description)]
  let data := Json.mkObj [("name", book.name), ("generatorVersion", generatorVersion), ("chapters", toJson chapters),
    ("catalog", ← Json.parse book.catalog), ("checks", toJson (book.laws.map Prod.fst)),
    ("examples", toJson (← book.examples))]
  let template := include_str "Report.html"
  return template.replace "<!--RULEBOOK-->" (data.compress.replace "<" "\\u003c")

end Reglur
