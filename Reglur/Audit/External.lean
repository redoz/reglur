import Reglur.Html.Book

namespace Reglur.Audit
open Lean Reader

structure Clause where
  target : String
  title : String
  statement : String
  suite : String
  groups : List String
deriving FromJson, ToJson

inductive TestOutcome where
  | passed
  | failed
  | skipped
deriving FromJson, ToJson, DecidableEq

structure TestResult where
  suite : String
  group : String
  name : String
  outcome : TestOutcome
  source : String
  id? : Option String := none
deriving FromJson, ToJson

/-- Evidence from independently run suites. A clause can cite several groups. -/
structure External where
  clauses : List Clause
  results : List TestResult
deriving FromJson, ToJson

namespace External

abbrev Groups := Std.HashMap (String × String) (Array TestResult)

def groups (evidence : External) : Groups :=
  evidence.results.foldl
    (fun index test =>
      let key := (test.suite, test.group)
      index.insert key ((index.getD key #[]).push test))
    {}

private def validSource (url : String) : Bool :=
  let authority := ((url.drop 8).toString.splitToList (fun c => "/?#".contains c)).headD ""
  let host := (authority.splitOn ":").headD ""
  let validPort :=
    match (authority.splitOn ":") with
    | [_] => true
    | [_, port] => port.toNat?.any (· ≤ 65535)
    | _ => false
  url.startsWith "https://" && validPort
    && (host.splitOn ".").all (fun label =>
      !label.isEmpty && ! label.startsWith "-" && ! label.endsWith "-"
        && label.toList.all (fun c => c.isAlphanum || c == '-'))
    && url.toList.all (fun c => c > ' ' && c != '\\')

def validate (evidence : External) (book : Book) : Except String Unit := do
  if evidence.clauses.isEmpty then throw "expected at least one external clause"
  let mut expected : Std.HashSet (String × String) := {}
  for clause in evidence.clauses do
    if [clause.target, clause.title, clause.statement, clause.suite].any (·.trimAscii.isEmpty)
        || clause.groups.isEmpty || clause.groups.any (·.trimAscii.isEmpty)
        || clause.groups.eraseDups != clause.groups then
      throw s!"invalid external clause: {clause.title}"
    unless book.requirements.any (text · "id" == clause.target)
        || book.chapters.any (text · "id" == clause.target) do
      throw s!"unknown requirement or chapter: {clause.target}"
    for group in clause.groups do
      expected := expected.insert (clause.suite, group)
  let mut missing := expected
  let mut seen : Std.HashSet (String × String × String) := {}
  for test in evidence.results do
    let key := (test.suite, test.group)
    unless expected.contains key do
      throw s!"unmapped external group: {test.suite}/{test.group}"
    missing := missing.erase key
    let identity := test.id?.getD test.name
    if test.name.trimAscii.isEmpty || identity.trimAscii.isEmpty || ! validSource test.source then
      throw s!"expected a named external test with an HTTPS source: {test.name}"
    let id := (test.suite, test.group, identity)
    if seen.contains id then
      throw s!"duplicate external result: {test.suite}/{test.group}/{test.name}"
    seen := seen.insert id
  if let some (suite, group) := missing.toList.head? then
    throw s!"missing external group: {suite}/{group}"

def status (evidence : External) : UInt32 :=
  if evidence.results.any (·.outcome == .failed) then
    1
  else if evidence.results.any (·.outcome == .skipped) then
    2
  else
    0

def summary (evidence : External) : String :=
  let count := fun outcome => evidence.results.countP (·.outcome == outcome)
  s!"External tests: {count .passed} passed, {count .failed} failed, {count .skipped} skipped"

end External
end Reglur.Audit
