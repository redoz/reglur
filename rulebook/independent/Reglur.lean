import Publication
import Search

namespace Reglur
open Lean Compiler

namespace Publication
elab (name := bookData) "book_data%" : term => do
  let root ← getCurrNamespace
  let some all := (assemblies.getState (← getEnv)).find? root | throwError "no book"
  let text := Syntax.mkStrLit (← catalog root all).compress
  Elab.Term.elabTerm (← `((Lean.Json.parse $text).toOption.get!)) none

elab "book_chapters%" : term => do
  let root ← getCurrNamespace
  let some all := (assemblies.getState (← getEnv)).find? root | throwError "no book"
  let chapters := (all.filter (·.tag == `chapterMark)).toList.mergeSort fun x y => Name.lt x.decl y.decl
  let data ← chapters.mapM fun c => do
    return Chapter.mk c.decl c.title c.note (owner chapters c.decl) (← references all.toList chapters c.decl)
  return toExpr data
end Publication

namespace Sugar
def chapterExt.getState (env : Environment) : Array Chapter :=
  (marks.getState env).filterMap fun m =>
    if m.tag == `chapterMark then some ⟨m.decl,m.title,m.note,none,[]⟩ else none

end Sugar

namespace Domain
structure Collection where
  field : Name
  entity : Name
  key : Name

inductive Declaration where
  | value
  | entity (key : Name)
  | relationship (source target : Name) (left right : Bounds)
  | lifecycle (field : Name)
  | domain (collections : Array Collection)

def registry.getState (env : Environment) : NameMap Declaration := Id.run do
  let mut result : NameMap Declaration := {}
  let all := marks.getState env
  for m in all do
    if m.tag == ``value then result := result.insert m.decl .value
    if m.tag == ``entity then result := result.insert m.decl (.entity (m.decl ++ m.note.toName))
    if m.tag == ``lifecycle then result := result.insert m.decl (.lifecycle m.targets.head!)
    if m.tag == ``relationship then
      let some info := env.find? m.decl | continue
      let .forallE _ a (.forallE _ b _ _) _ := info.type | continue
      let .ok (.arr #[x,y]) := Json.parse m.note | continue
      let bounds := fun j : Json => Bounds.mk ((j.getObjValD "min").getNat?.toOption.getD 0)
        (j.getObjValD "max").getNat?.toOption
      result := result.insert m.decl (.relationship a.constName! b.constName! (bounds x) (bounds y))
  for m in all do
    unless m.tag == ``domain do continue
    let mut collections := #[]
    for field in getStructureFields env m.decl do
      let projection := m.decl ++ field
      let some d := env.find? projection | continue
      let .forallE _ _ rows _ := d.type | continue
      let_expr List item := rows | continue
      let some entity := item.constName? | continue
      let some (.entity key) := result.find? entity | continue
      collections := collections.push (Collection.mk projection entity key)
    result := result.insert m.decl (.domain collections)
  return result
end Domain

structure Options where
  jobs : Nat := 1
  only : Option String := none
  stepSeconds : Nat := 60
  scenarioSeconds : Nat := 600
  runSeconds : Option Nat := none

def parseRun (opts : Options) : List String → Option (Options × String × List String)
  | [] => none
  | "--jobs" :: n :: rest => do parseRun {opts with jobs := ← n.toNat?} rest
  | "--only" :: s :: rest => parseRun {opts with only := some s} rest
  | "--step-seconds" :: n :: rest => do parseRun {opts with stepSeconds := ← n.toNat?} rest
  | "--scenario-seconds" :: n :: rest => do parseRun {opts with scenarioSeconds := ← n.toNat?} rest
  | "--run-seconds" :: n :: rest => do parseRun {opts with runSeconds := some (← n.toNat?)} rest
  | cmd :: rest => if cmd.startsWith "--" then none else some (opts,cmd,rest)

abbrev Names := Identity.Bindings
def Names.neverNamed (key : String × Nat) := s!"?{key.1}-{key.2}"
def Names.learn (ns : Names) (expected actual : Json) : Names :=
  (Identity.matchValue "" ns expected actual).getD ns
def Names.fill (ns : Names) (unknown : String × Nat → String) (j : Json) : Json :=
  if let .ok key := j.getObjValAs? (String × Nat) "$second.handle" then
    .str ((ns.lookup key).getD (unknown key))
  else Identity.translate "" ns j
def markOwnNames (run : String) := Identity.translate run []

def checkAnswer (ns : Names) (response notices : Json) (views : Sightings) (reply : Json)
    (key := "performed") : Except String (Names × Option String) := do
  let count := if key == "performedTogether" then response.getArr?.toOption.map (·.size) else none
  let actual ← readReport (views.map Prod.fst) reply key count
  let mut pairs := [(response,actual.returned)]
  unless actual.announced.isNull do pairs := pairs ++ [(notices,actual.announced)]
  let mut names := ns
  for (x,y) in pairs ++ views.map (fun (n,v) => (v,(actual.sightings.lookup n).getD .null)) do
    let some more := Identity.matchValue "" names x y | return (ns,some "mismatch")
    names := more
  return (names,none)

structure Script (A : Type) where
  name : String
  steps : List (Step A)

structure Possibility (M : Type) where
  model : M
  names : Names

def View.sees (o : View M) := o.observe

namespace Book
variable {M A R N : Type}

def ownerOf (b : Book M A R N) (id : Name) : Option Name :=
  (b.chapters.filter fun c => c.name != id && c.name.isPrefixOf id).getLast?.map (·.name)

def catalog (b : Book M A R N) := (b.metadata.getObjValD "catalog").compress
def fingerprint (b : Book M A R N) := (b.file.getObjValD "fingerprint").getStr?.toOption
def everythingToReach (b : Book M A R N) := b.targets

def randomScript (b : Book M A R N) (pick : M → Gen A) (i : Nat) : Script A :=
  ⟨s!"random {i}",(b.generate pick b.start i b.shortest b.longest).map fun a => ⟨[a],true⟩⟩

variable [DecidableEq A]

def recorded (b : Book M A R N) :=
  b.scenarios.map fun (name,s) => (name, (fun steps => Script.mk name (Array.toList steps)) <$> b.record s)

def scripts (b : Book M A R N) :=
  b.recorded.filterMap (·.2.toOption) ++ b.randomScripts.map fun (n,xs) => Script.mk n xs.toList

def examples [ToJson A] [ToJson R] (b : Book M A R N) : Except String (List Json) := do
  (← b.edition b.metadata).getObjValAs? _ "examples"

variable [ToJson R] [ToJson N]

def reachedByScripts (b : Book M A R N) (xs : List (Script A)) : List String := Id.run do
  let mut result := []
  for s in xs do
    let mut m := b.start
    for step in s.steps do
      for a in step.actions do
        let out := b.perform m a
        unless b.isFixture a do result := result ++ b.reached out
        m := out.model
  return result.eraseDups

def waysTogether [DecidableEq M] (b : Book M A R N) (h : Possibility M) (step : Step A) (reply : Json) :
    Except String (List (Possibility M)) := do
  return (← b.advanceBound "" [(h.model,h.names)] step reply).map fun (m,ns) => ⟨m,ns⟩

variable [ToJson A]

def foresee (b : Book M A R N) (h : Possibility M) (step : Step A) (order : List Nat) (run := "") :
    Json × Json × Json × M := Id.run do
  let (seen,model) := b.predict h.model step order
  let request := match step.actions with
    | [a] => Request.perform a step.thorough
    | xs => Request.together xs step.thorough
  return (Identity.translate run h.names (toJson request),seen.returned,seen.announced,model)

def rulesBreakLaws (b : Book M A R N) : List String := Id.run do
  let mut broken := []
  for script in b.scripts do
    let mut model := b.start
    for step in script.steps, i in [:script.steps.length] do
      let (seen,next) := b.predict model step (List.range step.actions.length)
      model := next
      if step.actions.any b.isFixture then continue
      if let some (title,problem) := firstFailure b.laws seen then
        let location := s!"{reprStr script.name}, step {i+1}"
        let message := match problem with
          | some msg => s!"the law {reprStr title} could not read the step: {msg}"
          | none => s!"the rules break the law {reprStr title}"
        broken := s!"{location}: {message}" :: broken
        break
  return broken.reverse
end Book
end Reglur
