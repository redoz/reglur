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
    if m.tag == ``entity then result := result.insert m.decl (.entity (.str m.decl m.note))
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

def parseRun (opts : Options) (args : List String) (lawMode := false) :
    Option (Options × String × List String) := do
  match args with
  | [] => none
  | "--jobs" :: n :: rest =>
    guard (!lawMode)
    parseRun {opts with jobs := ← n.toNat?} rest lawMode
  | "--only" :: s :: rest => parseRun {opts with only := some s} rest lawMode
  | "--step-seconds" :: n :: rest => parseRun {opts with stepSeconds := ← n.toNat?} rest lawMode
  | "--scenario-seconds" :: n :: rest =>
    guard (!lawMode)
    parseRun {opts with scenarioSeconds := ← n.toNat?} rest lawMode
  | "--run-seconds" :: n :: rest =>
    guard (!lawMode)
    parseRun {opts with runSeconds := some (← n.toNat?)} rest lawMode
  | cmd :: rest => if cmd.startsWith "--" then none else some (opts,cmd,rest)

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
  return (markOwnNames run (toJson request),markOwnNames run seen.returned,
    markOwnNames run seen.announced,model)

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

private def usage : IO UInt32 := do
  IO.eprintln "usage: list | chapters | vocabulary [--check] [FILE] | report FILE | run [OPTIONS] DRIVER [ARGS] | laws [OPTIONS DRIVER ARGS] | reach [OPTIONS]"
  return 2

private def vocabularyCommand (file : Json) (args : List String) : IO UInt32 := do
  match args with
  | [] => IO.println file.pretty
  | ["--check",path] =>
    let .ok saved := Json.parse (← IO.FS.readFile path) | return 1
    return if saved == file then 0 else 1
  | [path] =>
    if path.startsWith "--" then return ← usage
    IO.FS.writeFile path (file.pretty ++ "\n")
  | _ => return ← usage
  return 0

private def showChapters (chapters : List Chapter) : IO Unit := do
  let mut pending := (chapters.filter (·.parent.isNone)).map (·,"")
  while let (entry,indent) :: rest := pending do
    IO.println s!"{indent}{entry.title} ({entry.name})"
    unless entry.description.isEmpty do IO.println s!"{indent}  {entry.description}"
    unless entry.references.isEmpty do
      IO.println s!"{indent}  References: {String.intercalate ", " (entry.references.map Name.toString)}"
    let children := chapters.filter (·.parent == some entry.name)
    pending := children.map (·,indent ++ "  ") ++ rest

private def summary (t : Totals) : IO Unit := do
  let n := t.passed + t.failed + t.interrupted + t.skipped
  let cut := if t.interrupted == 0 then "" else s!", {t.interrupted} cut short"
  let skipped := if t.skipped == 0 then "" else s!", {t.skipped} not run"
  IO.println s!"{n} scenarios, {t.passed} passed, {t.failed} failed{cut}{skipped}, {t.steps} steps carried out"

variable [DecidableEq M] [Repr A]

private def reach (b : Book M A R N) (args : List String) : IO UInt32 := do
  let some pick := b.pickAction | return 2
  if b.vocabulary.isNone then return 2
  let mut options := args
  let mut everything := false
  let mut models := none
  let mut draws := none
  let mut tries := none
  let mut places := none
  while let flag :: tail := options do
    if flag == "--everything" then
      everything := true
      options := tail
      continue
    let value :: rest := tail | return ← usage
    options := rest
    match flag with
    | "--with" =>
      if models.isSome || draws.isSome || value.startsWith "--" then return ← usage
      return ← b.explore value rest.toArray (tries.getD 300) (← prefixForRun) (places.getD "") everything
    | "--places" => places := some value
    | _ =>
      let some n := value.toNat? | return ← usage
      match flag with
      | "--models" => models := some n
      | "--draws" => draws := some n
      | "--tries" => tries := some n
      | _ => return ← usage
  if tries.isSome || places.isSome then return ← usage
  let known ← IO.ofExcept (b.covered everything)
  let targets := b.targets
  let wanted := targets.filter (!known.contains ·)
  let (found,visits) := b.search pick wanted (models.getD 5000) (draws.getD 40)
  let missing := wanted.filter fun label => !(found.map Prod.fst).contains label
  let title ← IO.ofExcept (b.file.getObjValAs? String "rulebook")
  let basis := if everything then "there from the start" else "reached by the written scenarios"
  IO.println s!"rulebook \"{title}\": {targets.length} things to reach"
  IO.println s!"  {targets.length - wanted.length} {basis}"
  IO.println s!"  {found.length} more found by searching {visits} models"
  IO.println s!"  {missing.length} not found"
  unless missing.isEmpty do
    IO.println "\nNot found. Either the rules cannot do it, or the search did not go far enough:"
    let random := b.randomScripts.map fun (name,steps) =>
      (name, b.reachedByScripts [⟨name,steps.toList⟩])
    for label in missing do
      let note := match random.find? (·.2.contains label) with
        | none => ""
        | some (name,_) => s!"   (the scenario \"{name}\" reaches it)"
      IO.println ("  " ++ label ++ note)
  unless found.isEmpty do IO.println "\nScenarios for what was found:"
  for path in (found.map Prod.snd).eraseDups do
    let labels := found.filterMap fun (label,steps) => if steps == path then some label else none
    let mut model := b.start
    let mut response := Json.null
    for action in path do
      let outcome := b.perform model action
      model := outcome.model
      response := toJson outcome.returned
    IO.println (Suggestions.scenario b.file labels (path.map toJson) response)
  return 0

def main (b : Book M A R N) (args : List String) : IO UInt32 := do
  try
    match args with
    | ["list"] =>
      for s in b.scripts do IO.println s!"{s.name} ({s.steps.length} steps)"
      b.check
      return 0
    | ["chapters"] =>
      IO.println (← IO.ofExcept (b.file.getObjValAs? String "rulebook"))
      showChapters b.chapters
      return 0
    | "vocabulary" :: rest =>
      let some text := b.vocabulary | return 2
      vocabularyCommand (← IO.ofExcept (Json.parse text)) rest
    | ["report",path] =>
      let data ← IO.ofExcept (b.edition b.metadata)
      let html := (include_str "Edition.html").replace "<!--DATA-->" (data.compress.replace "<" "\\u003c")
      IO.FS.writeFile path html
      return 0
    | ["laws"] =>
      b.check
      if b.laws.isEmpty then return 2
      let broken := b.rulesBreakLaws
      (broken.take 10).forM IO.println
      IO.println s!"the rules keep every law in {b.scripts.length - broken.length}, and break one in {broken.length}"
      return if broken.isEmpty then 0 else 1
    | "laws" :: rest =>
      let some (opts,driver,extra) := parseRun {} rest true | return ← usage
      b.checkDriver driver extra.toArray (opts.stepSeconds * 1000) opts.only
    | "run" :: rest =>
      let some (opts,driver,extra) := parseRun {} rest | return ← usage
      let limits : Limits := {
        step := opts.stepSeconds * 1000, scenario := opts.scenarioSeconds * 1000,
        run := opts.runSeconds.map (· * 1000) }
      b.runDriver driver extra.toArray limits opts.only opts.jobs summary
    | "reach" :: rest => b.reach rest
    | _ => usage
  catch error =>
    IO.eprintln error
    return if args.head? == some "report" then 1 else 2
end Book
end Reglur
