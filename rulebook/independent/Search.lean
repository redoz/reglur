import Transport

namespace Reglur
open Lean

def Reach.label (who path value : String) :=
  who ++ ": " ++ (if path.isEmpty then "" else path ++ " is ") ++ value

namespace Targets

private def field (path key : String) := if path.isEmpty then key else path ++ "." ++ key

-- none enumerates the vocabulary; some null is a witnessed absent value.
partial def visit (types : Json) (who path : String) (shape : Json)
    (value : Option Json) (parents : List String := []) : List String := Id.run do
  let label := Reach.label who path
  if shape == .str "bool" then
    return [true,false].filterMap fun b =>
      if value.all (· == .bool b) then some (label (toString b)) else none
  if let .ok inner := shape.getObjVal? "option" then
    if value.any Json.isNull then return [label "missing"]
    return (if value.isNone then [label "missing"] else []) ++ [label "there"] ++
      visit types who path inner value parents
  if let .ok inner := shape.getObjVal? "list" then
    let item := fun x => visit types who (path ++ "[]") inner x parents
    let some xs := value | return [label "empty",label "not empty"] ++ item none
    let elements := xs.getArr?.toOption.getD #[]
    if elements.isEmpty then return [label "empty"]
    return [label "not empty"] ++ elements.toList.flatMap (fun x => item (some x))
  let .ok name := shape.getObjValAs? String "ref" | return []
  if parents.contains name then return []
  let entry := types.getObjValD name
  let fields := fun (defs : List Json) (base : String) (record : Option Json) =>
    defs.flatMap fun f =>
      let key := (f.getObjValD "name").getStr?.toOption.get!
      visit types who (field base key) (f.getObjValD "type")
        (record.map (·.getObjValD key)) (name :: parents)
  if let .ok defs := entry.getObjValAs? (List Json) "record" then
    return fields defs path value
  let .ok cases := entry.getObjValAs? (List Json) "choice" | return []
  return cases.flatMap fun c => Id.run do
    let tag := (c.getObjValD "name").getStr?.toOption.get!
    if value.any (fun v => v != .str tag && !(v.getObjVal? tag).isOk) then return []
    let defs := (c.getObjValAs? (List Json) "fields").toOption.getD []
    return label tag :: fields defs (field path tag) (value.map (·.getObjValD tag))

end Targets

namespace Suggestions

private def entries (j : Json) (key : String) :=
  (j.getObjValAs? (List Json) key).toOption.getD []

private def text (j : Json) (key : String) :=
  (j.getObjValAs? String key).toOption.getD ""

private def positional (s : String) :=
  if ["[","{","\""].any (s.startsWith ·) || (!s.contains ' ' && !s.startsWith "-")
  then s else "(" ++ s ++ ")"

private def tagAndBody (j : Json) : String × Json :=
  match j with
  | .str t => (t,.null)
  | .obj fields => fields.toList.headD ("",.null)
  | _ => ("",.null)

private partial def literal (types shape value : Json) : String := Id.run do
  if let some (_,n) := handleIn value then return toString n
  if let some s := ownNameIn value then return reprStr s
  if let .ok inner := shape.getObjVal? "option" then
    return if value.isNull then "none" else "some " ++ positional (literal types inner value)
  if let .ok inner := shape.getObjVal? "list" then
    let items := value.getArr?.toOption.getD #[]
    return "[" ++ ", ".intercalate (items.toList.map (literal types inner)) ++ "]"
  let .ok ref := shape.getObjValAs? String "ref" | return value.compress
  let desc := types.getObjValD ref
  let field := fun (obj f : Json) =>
    literal types (f.getObjValD "type") (obj.getObjValD (text f "name"))
  if (desc.getObjVal? "record").isOk then
    let parts := (entries desc "record").map fun f => text f "name" ++ " := " ++ field value f
    return "{ " ++ ", ".intercalate parts ++ " }"
  let (tag,body) := tagAndBody value
  let some item := (entries desc "choice").find? (text · "name" == tag) | return value.compress
  let args := (entries item "fields").map fun f => positional (field body f)
  return " ".intercalate (("." ++ tag) :: args)

private def call (file action : Json) : String := Id.run do
  let (name,body) := tagAndBody action
  let some decl := (entries file "actions").find? (text · "name" == name) | return name
  let inputs := entries decl "inputs"
  let parts := inputs.map fun input =>
    let key := text input "name"
    let arg := literal (file.getObjValD "types") (input.getObjValD "type") (body.getObjValD key)
    if inputs.length == 1 then positional arg else s!"({key} := {arg})"
  return " ".intercalate (name :: parts)

def scenario (file : Json) (labels : List String) (actions : List Json) (response : Json) :
    String := Id.run do
  let first := labels.headD ""
  let words := first.splitToList (!Char.isAlphanum ·)
  let id := "reaches" ++ String.join (words.map String.capitalize)
  let title := reprStr ("reaches " ++ first)
  let steps := actions.map (call file)
  let mut lines := #["", "/-- Found by `reach`. It reaches:", "",
    "\n".intercalate (labels.map ("* " ++ ·)) ++ " -/", s!"@[scenario {title}]",
    s!"def {id} : Scenario Unit := do"]
  let mut rest := steps.dropLast
  while let step :: _ := rest do
    let count := (rest.takeWhile (· == step)).length
    lines := lines.push (if count == 1 then "  " ++ step else s!"  times {count} ({step})")
    rest := rest.drop count
  let expected := literal (file.getObjValD "types") (file.getObjValD "returned") response
  return "\n".intercalate (lines.toList ++ ["  let result ← " ++ steps.getLast?.getD "",
    "  expect result = " ++ expected])

end Suggestions

namespace Book
variable {M A R N : Type}

def observations (book : Book M A R N) (model : Option M) : List String :=
  let views := (book.file.getObjValAs? (List Json) "observers").toOption.getD []
  (views.zip book.observers).flatMap fun (entry,v) =>
    Targets.visit (book.file.getObjValD "types") v.name "" (entry.getObjValD "view")
      (model.map v.observe)

def targets (book : Book M A R N) : List String :=
  let walk := fun who key => Targets.visit (book.file.getObjValD "types") who ""
    (book.file.getObjValD key) none
  walk "handed back" "returned" ++ walk "announced" "announced" ++ book.observations none

variable [ToJson R] [ToJson N] [DecidableEq A] [DecidableEq M]

def reached (book : Book M A R N) (out : Outcome M R N) : List String :=
  let walk := fun who key j => Targets.visit (book.file.getObjValD "types") who ""
    (book.file.getObjValD key) (some j)
  walk "handed back" "returned" (toJson out.returned) ++
    out.announced.flatMap (fun n => walk "announced" "announced" (toJson n)) ++
    book.observations (some out.model)

def written (book : Book M A R N) : Except String (List (String × Array (Step A))) :=
  book.scenarios.mapM fun (title,s) => do return (title,← book.record s)

def covered (book : Book M A R N) (everything : Bool) : Except String (List String) := do
  let mut hits := book.observations (some book.start)
  unless everything do
    for (_,steps) in ← book.written do
      let mut model := book.start
      for step in steps do
        for action in step.actions do
          let out := book.perform model action
          unless book.isFixture action do hits := hits ++ book.reached out
          model := out.model
  return hits.eraseDups

def search (book : Book M A R N) (pick : M → Gen A) (wanted : List String)
    (models := 5000) (draws := 40) : List (String × List A) × Nat := Id.run do
  let mut queue := #[(book.start, ([] : List A))]
  let mut found := #[]
  let mut missing := wanted
  let mut visited := 0
  for i in [:models] do
    if missing.isEmpty then break
    let some (model,path) := queue[i]? | break
    visited := visited + 1
    let choices := (List.range draws).map fun j => Gen.run (pick model) (i*draws+j)
    for action in choices.eraseDups do
      let mut current := model
      let mut trace := path
      for k in [:(if i < 50 then 60 else 1)] do
        let out := book.perform current action
        trace := trace ++ [action]
        let hits := if book.isFixture action then [] else book.reached out
        for hit in hits do
          if missing.contains hit then
            found := found.push (hit,trace)
            missing := missing.erase hit
        if missing.isEmpty || current == out.model then break
        if k == 0 && !queue.any (·.1 == out.model) then queue := queue.push (out.model,trace)
        current := out.model
      if missing.isEmpty then break
  return (found.toList,visited)

def suggestions (book : Book M A R N) (pick : M → Gen A) (everything : Bool) :
    Except String (List (List A)) := do
  let known ← book.covered everything
  let missing := book.targets.filter (!known.contains ·)
  return ((book.search pick missing).1.map Prod.snd).eraseDups

def extend (book : Book M A R N) (pick : M → Gen A) (pool : Array (List A)) (i : Nat) :
    List A :=
  let path := pool[Gen.run (Gen.below pool.size) i]?.getD []
  let model := path.foldl (fun m a => (book.perform m a).model) book.start
  path ++ book.generate pick model (7919*i+1) 1 9

variable [ToJson A]

def explore (book : Book M A R N) (cmd : String) (args : Array String) (tries : Nat)
    (word places : String) (everything := false) : IO UInt32 := do
  let some pick := book.pickAction | return 2
  let written ← IO.ofExcept (book.written)
  let suggested ← IO.ofExcept (book.suggestions pick true)
  let steps := fun (xs : List A) => xs.toArray.map fun a => Step.mk [a] true
  let baseline := (if everything then [] else written) ++ book.randomScripts ++
    (suggested.zipIdx.map fun (xs,i) => (s!"from the rules {i+1}",steps xs))
  let active ← IO.mkRef (none : Option Process)
  let seen ← IO.mkRef (#[] : Array String)
  let mut pool := #[]
  let mut failures := 0
  let mut interruptions := 0
  try
    for i in [:baseline.length + tries] do
      if failures ≥ 3 || interruptions ≥ 3 then break
      let (name,script) := match baseline[i]? with
        | some script => script
        | none =>
          let attempt := i-baseline.length
          (s!"search {attempt+1}",steps (book.extend pick pool attempt))
      if (← active.get).isNone then
        let p ← IO.Process.spawn {cmd,args,stdin := .piped,stdout := .piped}
        active.set (some p)
        greet p (book.file.getObjValD "fingerprint") ((← IO.monoMsNow) + 60000)
      let some p ← active.get | return 2
      let last ← IO.mkRef 0
      let result ← book.replay p name s!"{word}-x{i+1}" script 60000 ((← IO.monoMsNow) + 600000)
        fun n hit => do
          unless (← seen.get).contains hit do
            seen.modify (·.push hit)
            last.set n
      match result with
      | .interrupted =>
        interruptions := interruptions + 1
        discardProcess p
        active.set none
      | .failed => failures := failures + 1
      | .passed => pure ()
      let path := (script.extract 0 (← last.get)).toList.flatMap (·.actions)
      if !path.isEmpty && path.length ≤ 60 then pool := pool.push path
    if let some p ← active.get then
      p.stdin.putStrLn "\"stop\""
      p.stdin.flush
    let hits ← seen.get
    unless hits.isEmpty || places.isEmpty do
      IO.FS.writeFile places (String.join (hits.toList.mergeSort.map (· ++ "\n")))
    return if hits.isEmpty then 2 else if failures > 0 then 1 else if interruptions > 0 then 2 else 0
  finally
    if let some p ← active.get then discardProcess p

end Book
end Reglur
