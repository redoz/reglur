import Lean

/- A second implementation of the single-book language profile. Only Lean is
   on the import path. The differential harness is a separate process. -/
namespace Reglur
open Lean

structure Handle (kind : String) where
  index : Nat
deriving DecidableEq, Repr

instance : OfNat (Handle k) n := ⟨⟨n⟩⟩
instance : ToJson (Handle k) := ⟨fun h => Json.mkObj [("$second.handle",toJson (k,h.index))]⟩

structure OwnName (kind : String) where
  text : String
deriving DecidableEq, Repr

instance : ToJson (OwnName k) := ⟨fun n => Json.mkObj [("$second.own",n.text)]⟩

namespace Identity

abbrev Bindings := List ((String × Nat) × String)

-- Only predictions contain markers. Driver strings remain opaque even when
-- they look like an unknown name or already end with the run identifier.
partial def translate (run : String) (names : Bindings) (j : Json) : Json := Id.run do
  if let .ok key := j.getObjValAs? (String × Nat) "$second.handle" then
    return .str ((names.lookup key).getD s!"?{key.1}-{key.2}")
  if let .ok text := j.getObjValAs? String "$second.own" then
    return .str (if run.isEmpty then text else text ++ "-" ++ run)
  match j with
  | .arr xs => return .arr (xs.map (translate run names))
  | .obj xs => return Json.mkObj (xs.toList.map fun (k,v) => (k,translate run names v))
  | _ => return j

partial def matchValue (run : String) (names : Bindings) (expected actual : Json) :
    Option Bindings := do
  if let .ok key := expected.getObjValAs? (String × Nat) "$second.handle" then
    let .str value := actual | none
    if let some previous := names.lookup key then
      guard (previous == value)
      return names
    guard (!names.any fun (other,v) => other.1 == key.1 && v == value)
    return ((key,value) :: names).mergeSort fun a b =>
      a.1.1 < b.1.1 || (a.1.1 == b.1.1 && a.1.2 ≤ b.1.2)
  if (expected.getObjVal? "$second.own").isOk then
    guard (translate run names expected == actual)
    return names
  match expected, actual with
  | .arr xs, .arr ys =>
    guard (xs.size == ys.size)
    (xs.zip ys).foldlM (fun acc (x,y) => matchValue run acc x y) names
  | .obj xs, .obj ys =>
    guard (xs.size == ys.size)
    xs.toList.foldlM (fun acc (key,x) => do matchValue run acc x (← ys.get? key)) names
  | _, _ =>
    guard (expected == actual)
    return names

end Identity

structure Outcome (M R N : Type) where
  returned : R
  announced : List N
  model : M

inductive Silent
instance : ToJson Silent := ⟨fun n => nomatch n⟩

structure Observer (M V : Type) where
  name : String
  slow : Bool := false
  sees : M → V

structure Step (A : Type) where
  actions : List A
  thorough : Bool
deriving DecidableEq

structure Recording (M A R N : Type) where
  model : M
  perform : M → A → Outcome M R N
  last : Option (R × List N) := none
  steps : Array (Step A) := #[]
  thorough : Bool := true
  setup : A → Bool
  pending : Option (List A) := none

-- Failure on any path invalidates the entire scenario.
structure Paths (X : Type) where
  run : Except String (List X)

instance : Monad Paths where
  pure x := ⟨.ok [x]⟩
  bind xs f := ⟨do
    let branches ← xs.run
    return (← branches.mapM fun x => (f x).run).flatten⟩

instance : MonadExceptOf String Paths where
  throw e := ⟨.error e⟩
  tryCatch xs f := ⟨xs.run.tryCatch fun e => (f e).run⟩

abbrev Scenario (M A R N : Type) := StateT (Recording M A R N) Paths

namespace Scenario
variable {M A R N X : Type}

class Consume (R X : Type) where
  take : R → X
  discarded : Option X

instance : Consume R Unit := ⟨fun _ => (),some ()⟩
@[default_instance] instance : Consume R R := ⟨id,none⟩

def issue [Consume R X] (action : A) : Scenario M A R N X := do
  let state ← get
  if let some actions := state.pending then
    if state.setup action then throw "fixture inside together"
    let some x := Consume.discarded (R := R) (X := X) | throw "response inside together"
    set {state with pending := some (action :: actions)}
    return x
  let outcome := state.perform state.model action
  set { state with
    model := outcome.model
    last := some (outcome.returned, outcome.announced)
    steps := state.steps.push ⟨[action],state.thorough⟩ }
  return Consume.take outcome.returned

def together [DecidableEq M] (body : Scenario M A R N Unit) : Scenario M A R N Unit := do
  let start ← get
  if start.pending.isSome then throw "nested together"
  set {start with pending := some []}
  body
  let actions := (← get).pending.getD [] |>.reverse
  if actions.length < 2 then throw "too few actions"
  let mut frontier := [(start.model, List.range actions.length)]
  let mut finished := []
  let mut visited := 1
  for _ in actions do
    let mut next := []
    for (model, remaining) in frontier do
      let candidates ← remaining.mapM fun i => do
        let some a := actions[i]? | throw "invalid position"
        pure ((start.perform model a).model, remaining.erase i)
      if candidates.all (·.1 == model) then
        finished := model :: finished
        continue
      for candidate in candidates do
        unless next.contains candidate do
          visited := visited + 1
          if visited > 3000 then throw "recording search limit"
          next := candidate :: next
    frontier := next
    if frontier.isEmpty then break
  let model ← liftM (m := Paths) ⟨.ok (finished ++ frontier.map Prod.fst).eraseDups⟩
  set {start with model, last := none, steps := start.steps.push ⟨actions,start.thorough⟩}

def see (o : Observer M X) : Scenario M A R N X := do
  return o.sees (← get).model

def latest : Scenario M A R N (R × List N) := do
  let some pair := (← get).last | throw "no preceding response"
  return pair

def returned : Scenario M A R N R := Prod.fst <$> latest
def announced : Scenario M A R N (List N) := Prod.snd <$> latest

def quickly (s : Scenario M A R N X) : Scenario M A R N X := do
  let previous := (← get).thorough
  modify fun state => {state with thorough := false}
  let result ← s
  modify fun state => {state with thorough := previous}
  return result

def times (count : Nat) (s : Scenario M A R N X) : Scenario M A R N Unit := do
  for _ in [:count] do discard s

def requireThat (ok : Bool) : Scenario M A R N Unit := do
  unless ok do throw s!"expectation failed after {(← get).steps.size} steps"

macro "expect " condition:term : term => `(requireThat (decide $condition))
end Scenario

structure View (M : Type) where
  name : String
  slow : Bool
  observe : M → Json

def view {M V : Type} [ToJson V] (observer : Observer M V) : View M :=
  ⟨observer.name,observer.slow,toJson ∘ observer.sees⟩

structure Book (M A R N : Type) where
  vocabulary : Json
  start : M
  perform : M → A → Outcome M R N
  observers : List (View M)
  scenarios : List (String × Scenario M A R N Unit)
  isFixture : A → Bool
  laws : List (M → M → Bool) := []

namespace Book
variable {M A R N : Type}

variable [DecidableEq A]

def record (book : Book M A R N) (body : Scenario M A R N Unit) :
    Except String (Array (Step A)) := do
  let paths ← (body.run {model := book.start, perform := book.perform, setup := book.isFixture}).run
  let (_,state) :: rest := paths | throw "empty scenario search"
  unless rest.all (·.2.steps == state.steps) do throw "different scripts after together"
  return state.steps

def check (book : Book M A R N) : IO Unit := do
  for (title, body) in book.scenarios do
    if let .error why := book.record body then throw (IO.userError s!"{title}: {why}")

-- Replay only the script, without calling the scenario a second time to
-- determine any of the response, observations or law results.
def exportJson [ToJson A] [ToJson R] [ToJson N] (book : Book M A R N) : IO Json := do
  let mut scripts := #[]
  let mut broken := false
  for (title, body) in book.scenarios do
    let mut model := book.start
    let mut steps := #[]
    for step in ← IO.ofExcept (book.record body) do
      let before := model
      let mut responses := #[]
      let mut notices := #[]
      for a in step.actions do
        let out := book.perform model a
        responses := responses.push (toJson out.returned)
        notices := notices ++ out.announced.toArray.map toJson
        model := out.model
      let setup := step.actions.any book.isFixture
      if !setup && book.laws.any (fun law => !law before model) then broken := true
      let views := book.observers.filterMap fun v =>
        if v.slow && !step.thorough then none else
          some (Json.mkObj [("observer", v.name), ("view", v.observe model)])
      let response := if let #[one] := responses then one else Json.arr responses
      steps := steps.push (Json.mkObj [("actions",toJson step.actions), ("thorough",toJson step.thorough),
        ("setup",toJson setup), ("returned",response), ("announced",.arr notices),
        ("sightings",toJson views)])
    scripts := scripts.push (Json.mkObj [("name",title), ("steps",.arr steps)])
  return Json.mkObj [("vocabulary",book.vocabulary), ("scripts",.arr scripts), ("broken",toJson broken)]

open Identity

def advanceBound [DecidableEq M] [ToJson R] [ToJson N] (book : Book M A R N)
    (run : String) (models : List (M × Bindings)) (step : Step A) (answer : Json) :
    Except String (List (M × Bindings)) := do
  let count := step.actions.length
  let body ← answer.getObjVal? (if count == 1 then "performed" else "performedTogether")
  let response ← body.getObjVal? "returned"
  let replies ← if count == 1 then pure #[response] else response.getArr?
  unless replies.size == count do throw "response count"
  let notices := body.getObjValD "announced"
  let reported ← if notices.isNull then pure none else some <$> notices.getArr?
  let views ← body.getObjValAs? (List Json) "sightings"
  let requested := book.observers.filter fun v => step.thorough || !v.slow
  let seen ← views.mapM fun j => do
    return (← j.getObjValAs? String "observer", ← j.getObjVal? "view")
  unless (seen.map Prod.fst).mergeSort == (requested.map (·.name)).mergeSort do throw "observer names"
  let mut survivors := []
  for (initial,bindings) in models do
    let mut frontier := [(initial, List.range count, 0,bindings)]
    let mut visited := 0
    let mut completed := []
    for _ in step.actions do
      let mut next := []
      for (model,remaining,offset,names) in frontier do
        visited := visited + 1
        if visited > 3000 then throw "group search limit"
        let outcomes ← remaining.mapM fun i => do
          let some a := step.actions[i]? | throw "invalid position"
          pure (i, book.perform model a)
        if outcomes.all (fun (_,out) => out.model == model && out.announced.isEmpty) then
          if let some bound := outcomes.foldlM (fun acc (i,out) => do
              matchValue run acc (toJson out.returned) (← replies[i]?)) names then
            completed := (model,offset,bound) :: completed
          continue
        for (i,out) in outcomes do
          let some bound := matchValue run names (toJson out.returned) replies[i]! | continue
          let mut learned := bound
          let consumed := offset + out.announced.length
          if let some messages := reported then
            let some more := matchValue run bound (toJson out.announced)
              (.arr (messages.extract offset consumed)) | continue
            learned := more
          if remaining.length == 1 then
            completed := (out.model,consumed,learned) :: completed
            continue
          let candidate := (out.model, remaining.erase i, consumed,learned)
          unless next.contains candidate do next := candidate :: next
      frontier := next
      if frontier.isEmpty then break
    for (model,offset,names) in completed do
      if reported.any (·.size != offset) then continue
      if let some finalNames := requested.foldlM (fun acc v => do
          matchValue run acc (v.observe model) (← seen.lookup v.name)) names then
        let candidate := (model,finalNames)
        unless survivors.contains candidate do survivors := candidate :: survivors
        if survivors.length > 2000 then throw "alternative limit"
  return survivors

def advance [DecidableEq M] [ToJson R] [ToJson N] (book : Book M A R N)
    (models : List M) (step : Step A) (answer : Json) : Except String (List M) := do
  return (← book.advanceBound "" (models.map (·,[])) step answer).map Prod.fst
end Book

namespace Compiler
open Elab Command Meta

structure Mark where
  tag : Name
  decl : Name
  title : String
deriving Inhabited

initialize marks : EnvExtension (Array Mark) ← registerEnvExtension (pure #[])

syntax (name := action) &"action" (ppSpace str)? : attr
syntax (name := fixture) &"fixture" (ppSpace str)? : attr
syntax (name := handler) &"handler" : attr
syntax (name := observer) &"observer" : attr
syntax (name := scenario) &"scenario" ppSpace str : attr
syntax (name := transition) &"transition" ppSpace str : attr
syntax (name := invariant) &"invariant" ppSpace str : attr
syntax (name := illustrates) &"illustrates" "[" ident,+ "]" : attr

initialize
  for tag in [``action, ``fixture, ``handler, ``observer, ``scenario, ``transition, ``«invariant», ``illustrates] do
    registerBuiltinAttribute {
      name := Name.mkSimple tag.getString!
      descr := "single-book declaration"
      add := fun decl stx scope => do
        unless scope == .global do throwError "expected global declaration"
        let title := (stx.getArgs.findSome? fun arg =>
          arg.isStrLit? <|> arg.getArgs.findSome? Syntax.isStrLit?).getD ""
        modifyEnv fun env => marks.modifyState env (·.push ⟨tag,decl,title⟩)
    }

def emit (source : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command source with
  | .error msg => throwError "{msg}\n{source}"
  | .ok cmd => elabCommand cmd

abbrev Fields := List (String × Expr)

def signature (name : Name) : MetaM (Fields × Expr) := do
  let type := (← getConstInfo name).type
  forallTelescope type fun args result => do
    let fields ← args.toList.mapM fun arg => do
      let binding ← arg.fvarId!.getDecl
      return (binding.userName.toString,binding.type)
    return (fields, ← whnfR result)

def render (e : Expr) : MetaM String := do
  withOptions (fun options => options.setBool `pp.fullNames true) do
    return (← ppExpr e).pretty

structure Operation where
  name : String
  input : Fields
  call : String
  setup : Bool
  result : Expr
deriving Inhabited

def operations (all : Array Mark) : MetaM (Array Operation) := do
  let handlers ← (all.filter (·.tag == ``handler)).mapM fun h => do
    let (args, ret) ← signature h.decl
    let [(_,model),(_,request)] := args | throwError "handler arity"
    return (request,h.decl,model,ret)
  let mut ops := #[]
  for step in all do
    unless [``action,``fixture].contains step.tag do continue
    let name := step.decl.getString!
    let setup := step.tag == ``fixture
    let op ← if isStructure (← getEnv) step.decl then do
        if setup then throwError "a fixture must be a function"
        let #[( _,h,_,ret)] := handlers.filter (fun t => t.1 == mkConst step.decl)
          | throwError "expected exactly one handler for {name}"
        let (fields,_) ← signature (step.decl ++ `mk)
        let values := String.intercalate " " (fields.map Prod.fst)
        pure (Operation.mk name.decapitalize fields s!"{h} __prior ({step.decl}.mk {values})" false ret)
      else do
        let (_ :: fields, ret) ← signature step.decl | throwError "missing model"
        let values := String.intercalate " " (fields.map Prod.fst)
        pure (Operation.mk name fields s!"{step.decl} __prior {values}" setup ret)
    let parts := step.title.splitOn "{"
    if parts.head!.contains '}' then throwError "unbalanced title"
    for part in parts.drop 1 do
      let [key, _] := part.splitOn "}" | throwError "unbalanced title"
      unless (op.input.map Prod.fst).contains key do throwError "unknown placeholder {key}"
    unless op.result.isAppOfArity ``Outcome 3 do throwError "expected Outcome"
    ops := ops.push op
  return ops

syntax "declare_actions" (&"starting" &"from" term)? : command

elab_rules : command
| `(declare_actions $[starting from $initial]?) => do
  let ops ← liftTermElabM (operations (marks.getState (← getEnv)))
  let some first := ops[0]? | throwError "no actions"
  let #[model,reply,notice] := first.result.getAppArgs | throwError "expected outcome"
  let m ← liftTermElabM (render model)
  let r ← liftTermElabM (render reply)
  let n ← liftTermElabM (render notice)
  let mut cases := "inductive Action where\n"
  let mut dispatch := s!"def perform (__prior : {m}) : Action → Reglur.Outcome {m} ({r}) ({n})\n"
  let mut setup := "def isFixture : Action → Bool\n"
  let mut steps := #[]
  for op in ops do
    unless ← liftTermElabM (isDefEq op.result first.result) do throwError "inconsistent outcome"
    let params ← op.input.mapM fun (key,type) => do
      return s!"({key} : {← liftTermElabM (render type)})"
    let args := String.intercalate " " params
    let pattern := "." ++ op.name ++ " " ++ String.intercalate " " (op.input.map Prod.fst)
    cases := cases ++ s!"  | {op.name} {args}\n"
    dispatch := dispatch ++ s!"  | {pattern} => {op.call}\n"
    setup := setup ++ s!"  | .{op.name} .. => {op.setup}\n"
    steps := steps.push ("def " ++ op.name ++ " {X : Type} [Reglur.Scenario.Consume (" ++ r ++
      ") X] " ++ args ++ " : Scenario X := Reglur.Scenario.issue (" ++ pattern ++ ")")
  emit (cases ++ "deriving DecidableEq, Repr")
  emit dispatch
  emit setup
  emit s!"abbrev Scenario := Reglur.Scenario {m} Action ({r}) ({n})"
  let start := initial.bind (·.raw.reprint)
  emit ("def initialModel : " ++ m ++ " := " ++ start.getD "{}")
  for step in steps do emit step

structure Schema where
  types : Json := Json.mkObj []
  deriveNames : Array Name := #[]

def field (key : String) (shape : Json) : MetaM Json := do
  if key.isEmpty || key.endsWith "?" then throwError "invalid wire field {key}"
  return Json.mkObj [("name",key),("type",shape)]

partial def describe (type : Expr) : StateT Schema MetaM Json := do
  let name := type.getAppFn.constName!
  if [``Nat,``Int,``String,``Bool].contains name then return .str name.getString!.toLower
  if name == ``Silent then return .null
  if name == ``OwnName then return .str "string"
  if name == ``Handle then
    let .lit (.strVal kind) := type.appArg! | throwError "expected a literal handle kind"
    return Json.mkObj [("handle",kind)]
  if [``Array,``List,``Option].contains name then
    return Json.mkObj [(if name == ``Option then "option" else "list", ← describe type.appArg!)]
  let label := name.getString!
  let ref := Json.mkObj [("ref",label)]
  if ((← get).types.getObjVal? label).isOk then return ref
  let .inductInfo info ← getConstInfo name | throwError "expected a record or choice"
  unless info.numParams == 0 do throwError "parameterised records outside profile"
  modify fun s => {s with types := s.types.setObjVal! label .null}
  let mut cases := #[]
  for ctor in info.ctors do
    let (args,_) ← signature ctor
    let fields ← args.mapM fun (key,t) => do
      field key (← describe t)
    cases := cases.push (Json.mkObj [("name",ctor.getString!),("fields",toJson fields)])
  let entry := if isStructure (← getEnv) name then
      Json.mkObj [("record",cases[0]!.getObjValD "fields")]
    else Json.mkObj [("choice",.arr cases)]
  modify fun s => {types := s.types.setObjVal! label entry, deriveNames := s.deriveNames.push name}
  return ref

def schema (title : String) (ops : Array Operation) (views : Array Mark) : StateT Schema MetaM Json := do
  let actions ← ops.mapM fun op => do
    let inputs ← op.input.mapM fun (key,t) => do
      field key (← describe t)
    let item := Json.mkObj [("name",op.name),("inputs",toJson inputs)]
    return if op.setup then item.setObjVal! "fixture" (.bool true) else item
  let observers ← views.mapM fun v => do
    let t := (← getConstInfo v.decl).type.appArg!
    return Json.mkObj [("name",v.decl.getString!),("view",← describe t)]
  let #[_,r,n] := ops[0]!.result.getAppArgs | throwError "expected outcome"
  let response ← describe r
  let notice ← describe n
  return Json.mkObj [("rulebook",title),("reglur",toJson (1 : Nat)),("types",(← get).types),
    ("returned",response),("announced",notice),("actions",.arr actions),("observers",.arr observers)]

def complete {M : Type} (text : String) (views : List (View M)) : Json := Id.run do
  let file := (Json.parse text).toOption.get!
  let observers := (file.getObjValD "observers").getArr?.toOption.get!
  let entries := views.zipWith (fun v j =>
    (j.setObjVal! "shownAs" v.name).setObjVal! "slow" (toJson v.slow)) observers.toList
  let body := file.setObjVal! "observers" (toJson entries)
  return body.setObjVal! "fingerprint" (.str (toString (hash body.compress)))

syntax "declare_rulebook " str
    (" where " &"laws" " := " "laws_for% " ident "[" ident,+ "]")? : command

elab_rules : command
| `(declare_rulebook $title:str $[where laws := laws_for% $obName:ident [$ids:ident,*]]?) => do
  let all := marks.getState (← getEnv)
  let ops ← liftTermElabM (operations all)
  if ops.isEmpty then throwError "no actions"
  let views := all.filter (·.tag == ``observer)
  let (file,state) ← liftTermElabM ((schema title.getString ops views).run {})
  for name in state.deriveNames do
    emit s!"deriving instance Lean.ToJson for {name}"
  emit "deriving instance Lean.ToJson for Action"
  let #[m,r,n] := ops[0]!.result.getAppArgs | throwError "expected outcome"
  let model ← liftTermElabM (render m)
  let reply ← liftTermElabM (render r)
  let notices ← liftTermElabM (render n)
  let viewList := views.toList.map fun v => s!"Reglur.view {v.decl}"
  let scripts := (all.filter (·.tag == ``scenario)).toList.map fun s =>
    s!"({reprStr s.title},{s.decl})"
  let mut laws := #[]
  if let some names := ids then
    let some o := obName | throwError "missing observer"
    for id in names.getElems do
      let law ← liftTermElabM (Elab.realizeGlobalConstNoOverloadWithInfo id)
      let some mark := all.find? (·.decl == law) | throwError "unknown law"
      let before := if mark.tag == ``transition then s!"({o.getId}.sees a)" else ""
      laws := laws.push s!"fun a b => @decide ({law} {before} ({o.getId}.sees b)) (by unfold {law}; infer_instance)"
  emit s!"def observed : List (Reglur.View {model}) := [{String.intercalate "," viewList}]"
  emit s!"def rulebook : Reglur.Book {model} Action ({reply}) ({notices}) := ⟨Reglur.Compiler.complete {reprStr file.compress} observed, initialModel, perform, observed, [{String.intercalate "," scripts}], isFixture, [{String.intercalate "," laws.toList}]⟩"

end Compiler
end Reglur
