import Reglur.Reading

namespace Reglur
open Lean

private def previewTable (rows : List Reading.Decision) (indent : String) : List String :=
  rows.map fun row => indent ++ "  " ++ row.condition ++ " → " ++ row.response

private def previewClause (clause : Reading.Clause) : String := Id.run do
  let indent := if clause.when.isEmpty then "" else "  "
  let heading := if clause.when.isEmpty then [] else [clause.when ++ ":"]
  let mut lines := heading ++ clause.requirements.map (indent ++ ·)
  for group in clause.groups do
    if !group.heading.isEmpty then lines := lines ++ [indent ++ group.heading ++ ":"]
    let prefixText := if group.heading.isEmpty then indent else indent ++ "  - "
    lines := lines ++ group.lines.map (prefixText ++ ·)
  lines := lines ++ previewTable clause.decisions indent
  if let some m := clause.meaning then
    if let some explanation := m.explanation then
      lines := lines ++ [indent ++ m.term.capitalize ++ ": " ++ explanation]
    if let some responses := m.responses then
      lines :=
        lines ++ [
          indent ++ m.term.capitalize ++ " when the expected response is one of: "
            ++ String.intercalate ", " responses
        ]
      unless m.responseTable.isEmpty do
        lines :=
          lines ++ [indent ++ "Expected response (first match):"]
            ++ previewTable m.responseTable indent
  return String.intercalate "\n" lines

/--
Preview a requirement in Lean before assembling the book:
`#eval Reglur.preview ``myRule`.
-/
def preview (name : Name) : MetaM Format := do
  let env ← getEnv
  checkAnnotations fun role n => role == `requirement && n == name
  let (kind, title) ←
    if let some title := (Sugar.ruleExt.getState env).find? name then
      pure ("rule", title)
    else if let some law := (Sugar.lawExt.getState env).find? name then
      pure (if law.kind == .invariant then "invariant" else "transition", law.title)
    else
      throwError "`{name}` is not a rule, invariant or transition"
  let some value := (← getConstInfo name).value?
    | throwError "no definition for `{name}`"
  let some clauses ← Reading.describe kind value
    | do
      let statement ← withOptions (·.setBool `pp.funBinderTypes true) (Meta.ppExpr value)
      return .text s!"{title}\
        \n\
        \nNo complete English reading. Checked Lean statement:\
        \n{statement.pretty 88}"
  return .text <| String.intercalate "\n\n" (title :: clauses.map previewClause)

end Reglur
