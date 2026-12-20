import Lean

/- A second implementation of the single-book language profile. Only Lean is
   on the import path. The differential harness is a separate process. -/
namespace Reglur
open Lean

structure Handle (kind : String) where
  index : Nat
deriving DecidableEq, Hashable, Ord, Inhabited

instance : OfNat (Handle k) n := ⟨⟨n⟩⟩
instance : Repr (Handle k) := ⟨fun h _ => repr h.index⟩
instance : ToString (Handle k) := ⟨fun h => toString h.index⟩

structure OwnName (kind : String) where
  text : String
deriving DecidableEq, Hashable, Ord, Inhabited

instance : Coe String (OwnName k) := ⟨OwnName.mk⟩
instance : Repr (OwnName k) := ⟨fun n _ => repr n.text⟩
instance : ToString (OwnName k) := ⟨OwnName.text⟩

private def marker (tag kind field : String) (payload : Json) : Json :=
  Json.mkObj [(tag,Json.mkObj [("kind",kind),(field,payload)])]

instance : ToJson (Handle k) := ⟨fun h => marker "$handle" k "index" (toJson h.index)⟩
instance : ToJson (OwnName k) := ⟨fun n => marker "$own" k "text" n.text⟩

private def unpack [FromJson α] (tag field : String) (value : Json) : Option (String × α) := do
  let body ← (value.getObjVal? tag).toOption
  guard ((← value.getObj?.toOption).size == 1 && (← body.getObj?.toOption).size == 2)
  return (← (body.getObjValAs? String "kind").toOption, ← (body.getObjValAs? α field).toOption)

def handleIn : Json → Option (String × Nat) := unpack "$handle" "index"
private def ownIn : Json → Option (String × String) := unpack "$own" "text"
def ownNameIn (j : Json) := (ownIn j).map Prod.snd

private def decodeName (k : String) (read : Json → Option (String × α)) (wire : String → α)
    (value : Json) : Except String α := do
  if let .str text := value then return wire text
  if let some (kind, v) := read value then
    if kind == k then return v
  throw s!"expected a {k} name"

instance : FromJson (Handle k) := ⟨fun j => Handle.mk <$> decodeName k handleIn (fun s => (hash s).toNat) j⟩
instance : FromJson (OwnName k) := ⟨fun j => OwnName.mk <$> decodeName k ownIn id j⟩

private partial def substitute (read : Json → Option Json) (j : Json) : Json := Id.run do
  if let some result := read j then return result
  match j with
  | .arr xs => return .arr (xs.map (substitute read))
  | .obj xs => return Json.mkObj (xs.toList.map fun (k,v) => (k,substitute read v))
  | _ => return j

def markOwnNames (run : String) := substitute fun j =>
  (ownNameIn j).map fun text => Json.str (if run.isEmpty then text else text ++ "-" ++ run)

abbrev Names := List ((String × Nat) × String)
def Names.neverNamed (k : String) (i : Nat) := Json.str s!"?{k}-{i}"
def Names.yetToBeNamed (k : String) (_ : Nat) := Json.str s!"(a new {k})"
def Names.fill (ns : Names) (unknown : String → Nat → Json) := substitute fun j =>
  (handleIn j).map fun key => ((ns.lookup key).map Json.str).getD (unknown key.1 key.2)

partial def Names.learn (ns : Names) (expected actual : Json) : Names := Id.run do
  if let some key := handleIn expected then
    let .str name := actual | return ns
    if ns.any fun (other,v) => other == key || (other.1 == key.1 && v == name) then return ns
    return (key,name) :: ns
  match expected, actual with
  | .arr xs, .arr ys => return (xs.zip ys).foldl (fun acc (x,y) => learn acc x y) ns
  | .obj xs, .obj ys =>
    return xs.toList.foldl (fun acc (k,x) => (ys.get? k).elim acc (learn acc x)) ns
  | _, _ => return ns

def shown [ToJson α] (value : α) : String :=
  let plain := Names.fill [] (fun _ i => toJson i) (markOwnNames "" (toJson value))
  plain.getStr?.toOption.getD plain.compress

namespace Identity

abbrev Bindings := Names

-- Only predictions contain markers. Driver strings remain opaque even when
-- they look like an unknown name or already end with the run identifier.
def translate (run : String) (names : Bindings) (j : Json) : Json :=
  names.fill Names.neverNamed (markOwnNames run j)

partial def matchValue (run : String) (names : Bindings) (expected actual : Json) :
    Option Bindings := do
  if let some key := handleIn expected then
    let .str value := actual | none
    if let some previous := names.lookup key then
      guard (previous == value)
      return names
    guard (!names.any fun (other,v) => other.1 == key.1 && v == value)
    return ((key,value) :: names).mergeSort fun a b =>
      a.1.1 < b.1.1 || (a.1.1 == b.1.1 && a.1.2 ≤ b.1.2)
  if (ownNameIn expected).isSome then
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
  orders : List (List Nat) := []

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
variable {Model Action Returned Announced : Type}

class Consume (R X : Type) where
  take : R → X
  discarded : Option X

instance : Consume R Unit := ⟨fun _ => (),some ()⟩
@[default_instance] instance : Consume R R := ⟨id,none⟩

private def stop (reason : String) : Scenario M A R N X := do
  throw s!"after {(← get).steps.size} steps: {reason}"

def fail {α : Type} (message : String) : Scenario Model Action Returned Announced α := do
  let orders := (← get).orders
  if orders.isEmpty then stop message else
    let trace := orders.map fun xs => String.intercalate ", " (xs.map toString)
    stop (message ++ "\n  when the steps taken together happen in the order " ++
      String.intercalate "; then " trace)

def issue [Consume R X] (action : A) : Scenario M A R N X := do
  let state ← get
  if let some actions := state.pending then
    if state.setup action then return ← stop "run fixtures separately, outside `together`"
    let some x := Consume.discarded (R := R) (X := X) |
      return ← stop "inside `together` a step cannot be asked what it handed back: that depends on which step came first"
    set {state with pending := some (action :: actions)}
    return x
  let outcome := state.perform state.model action
  set { state with
    model := outcome.model
    last := some (outcome.returned, outcome.announced)
    steps := state.steps.push ⟨[action],state.thorough⟩ }
  return Consume.take outcome.returned

private def explore [BEq M] (start : Recording M A R N) (actions : List A) :
    Option (List (M × List Nat)) := Id.run do
  let mut stack := [(start.model, actions.zipIdx 1, ([] : List Nat))]
  let mut seen : Array (M × List Nat) := #[]
  let mut results := #[]
  while let (model, pending, order) :: tail := stack do
    stack := tail
    let positions := pending.map Prod.snd
    if seen.contains (model, positions) then continue
    if seen.size == 3000 then return none
    seen := seen.push (model, positions)
    let moves := pending.map fun (a,i) => ((start.perform model a).model, i)
    if moves.all (·.1 == model) then
      unless results.any (fun pair => pair.1 == model) do
        results := results.push (model, order.reverse ++ positions)
    else
      for (after,i) in moves do
        stack := (after, pending.filter (·.2 != i), i :: order) :: stack
  return some results.toList

def together [BEq Model] (steps : Scenario Model Action Returned Announced Unit) :
    Scenario Model Action Returned Announced Unit := do
  let start ← get
  if start.pending.isSome then return ← stop "`together` cannot be used inside `together`"
  set {start with pending := some []}
  steps
  let actions := (← get).pending.getD [] |>.reverse
  if actions.length < 2 then return ← stop "`together` needs at least two steps"
  let some alternatives := explore start actions |
    return ← stop "the steps taken together can leave more different models on the way than can be looked at: take fewer together, or steps that get in each other's way"
  let (model,order) ← liftM (m := Paths) ⟨.ok alternatives⟩
  set { start with
    model, last := none, orders := start.orders ++ [order]
    steps := start.steps.push ⟨actions,start.thorough⟩ }

def see {View : Type} (observer : Observer Model View) :
    Scenario Model Action Returned Announced View := do
  return observer.sees (← get).model

def latest (what : String) : Scenario M A R N (R × List N) := do
  let some pair := (← get).last |
    if (← get).orders.isEmpty then stop s!"nothing has been done yet, so nothing was {what}"
    else stop s!"the latest steps were taken together, so no one thing was {what}"
  return pair

def returned : Scenario Model Action Returned Announced Returned := Prod.fst <$> latest "handed back"
def announced : Scenario Model Action Returned Announced (List Announced) := Prod.snd <$> latest "announced"

def quickly {α : Type} (steps : Scenario Model Action Returned Announced α) :
    Scenario Model Action Returned Announced α := do
  let previous := (← get).thorough
  modify fun state => {state with thorough := false}
  let result ← steps
  modify fun state => {state with thorough := previous}
  return result

def times {α : Type} (count : Nat) (steps : Scenario Model Action Returned Announced α) :
    Scenario Model Action Returned Announced Unit := do
  for _ in [:count] do discard steps

def expectThat (condition : Prop) [Decidable condition]
    (otherwise := "what was expected does not hold") : Scenario Model Action Returned Announced Unit :=
  if condition then pure () else fail otherwise

def expectEqual {α : Type} [BEq α] [Repr α] (actual expected : α) :
    Scenario Model Action Returned Announced Unit :=
  if actual == expected then pure ()
  else fail s!"expected {repr expected}\nbut the rules give {repr actual}"

def verify (verdict : Option String) : Scenario Model Action Returned Announced Unit :=
  verdict.elim (pure ()) fail

def check (what : String) (holds : Bool) : Option String :=
  if holds then none else some what

def checkEqual {α : Type} [Repr α] (what : String) (actual expected : α)
    [Decidable (actual = expected)] : Option String :=
  if decide (actual = expected) then none
  else some s!"{what}\n  expected:       {repr expected}\n  the rules give: {repr actual}"

elab "expect_location% " text:str : term => do
  let pos := (← getFileMap).toPosition ((← getRef).getPos?.getD 0)
  let file := (System.FilePath.mk (← getFileName)).fileName.getD ""
  return toExpr s!"{file}:{pos.line}: expect {text.getString}"

open Elab Term in
elab "scenario_verdict% " location:term:max p:term : term => do
  if let `($left = $right) := p then
    let detailed ← `(checkEqual $location ($left) ($right))
    let result ← observing? <| withoutErrToSorry do
      let value ← elabTerm detailed none
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars value
    if let some value := result then return value
  elabTerm (← `(check $location (decide ($p)))) none

syntax "expect " term : doElem
macro_rules
  | `(doElem| expect $p) => do
    let location ← withRef p `(expect_location% $(quote (p.raw.reprint.getD "").trimAscii.toString))
    `(doElem| verify (scenario_verdict% ($location) $p))

end Scenario

structure View (M : Type) where
  name : String
  slow : Bool
  observe : M → Json

def view {M V : Type} [ToJson V] (observer : Observer M V) : View M :=
  ⟨observer.name,observer.slow,toJson ∘ observer.sees⟩

structure Rng where
  state : Nat

def Rng.seeded (seed : Nat) : Rng := ⟨((seed + 1) * 11400714819323198485) % 2^64⟩
def Rng.below (r : Rng) (n : Nat) : Nat × Rng :=
  let state := (r.state * 6364136223846793005 + 1442695040888963407) % 2^64
  ((state / 2^32) % n,⟨state⟩)

abbrev Gen := StateM Rng

namespace Gen
def run (gen : Gen α) (seed : Nat) : α :=
  (StateT.run gen (Rng.seeded seed)).1

def below (n : Nat) : Gen Nat := fun r => r.below n

def chance (percent : Nat) : Gen Bool := do return (← below 100) < percent
def oneOf [Inhabited α] (choices : List α) : Gen α := do
  let i ← below choices.length
  return choices.getD i default

def weighted [Inhabited α] (choices : List (Nat × Gen α)) : Gen α := do
  let mut draw ← below (choices.map Prod.fst).sum
  for (weight,g) in choices do
    if draw < weight then return ← g
    draw := draw - weight
  return default
end Gen

abbrev Sightings := List (String × Json)

structure DriverReport where
  returned : Json
  announced : Json
  sightings : Sightings

def readReport (names : List String) (reply : Json) (key : String) (count : Option Nat := none) :
    Except String DriverReport := do
  let body ← reply.getObjVal? key
  let response ← body.getObjVal? "returned"
  if let some n := count then
    unless (← response.getArr?).size == n do throw "wrong number of responses"
  let notices := body.getObjValD "announced"
  unless notices.isNull || notices.getArr?.isOk do throw "invalid announcements"
  let views ← (← body.getObjValAs? (List Json) "sightings").mapM fun j => do
    return (← j.getObjValAs? String "observer", ← j.getObjVal? "view")
  unless (views.map Prod.fst).mergeSort == names.mergeSort do throw "observer names"
  return ⟨response,notices,views⟩

structure Seen where
  action : Option Json
  returned : Json
  announced : Json
  before : Sightings
  after : Sightings

structure Law where
  title : String
  check : Seen → Except String (Option Bool)
  source : Option Name

def Law.ofCheck (title : String) (check : Seen → Except String (Option Bool)) : Law :=
  ⟨title, check, none⟩

def Law.fromDeclaration (name : Name) (law : Law) : Law := { law with source := some name }

structure Rule (I O : Type) where
  name : Name
  title : String
  permits : I → O → Bool

structure Rules (I O : Type) where
  requirements : List (Rule I O)

inductive Resolution (O : Type) where
  | conflict | ambiguous | unique (answer : O)

namespace Rules
def empty : Rules I O := ⟨[]⟩
def permits (rs : Rules I O) (i : I) (o : O) := rs.requirements.all (·.permits i o)

def resolve [DecidableEq O] (rs : Rules I O) (i : I) (offers : List O) : Resolution O :=
  match (offers.filter (rs.permits i)).eraseDups with
  | [] => .conflict
  | [o] => .unique o
  | _ => .ambiguous

def laws (rs : Rules I O) (read : Seen → Except String (Option (I × O))) : List Law :=
  rs.requirements.map fun r =>
    ⟨r.title, fun seen => do
      return (← read seen).map fun (i,o) => r.permits i o
    , some r.name⟩
end Rules

private def reading [FromJson V] (name : String) (views : Sightings) : Except String V := do
  let some value := views.lookup name | throw s!"missing observation: {name}"
  fromJson? value

def stateLaw [FromJson V] (o : Observer M V) (title : String) (test : V → Bool) : Law :=
  Law.ofCheck (o.name ++ ": " ++ title) fun s => do return some (test (← reading o.name s.after))

def changeLaw [FromJson V] (o : Observer M V) (title : String) (test : V → V → Bool) : Law :=
  Law.ofCheck (o.name ++ ": " ++ title) fun s => do
    return some (test (← reading o.name s.before) (← reading o.name s.after))

structure Chapter where
  name : Name
  title : String
  description : String
  parent : Option Name
  references : List Name
deriving ToExpr

structure Start (M : Type) where
  model : M

structure Program (M A R N : Type) where
  body : Scenario M A R N Unit

instance : Coe (Scenario M A R N Unit) (Program M A R N) := ⟨Program.mk⟩
instance : Coe (Program M A R N) (Scenario M A R N Unit) := ⟨Program.body⟩
instance : CoeFun (Program M A R N) (fun _ =>
    (M → A → Outcome M R N) → Start M → Except String (List (Unit × Recording M A R N))) :=
  ⟨fun p perform start => (p.body.run {model := start.model, perform, setup := fun _ => false}).run⟩

structure Book (M A R N : Type) where
  file : Json
  start : M
  perform : M → A → Outcome M R N
  observers : List (View M)
  scenarios : List (String × Program M A R N)
  isFixture : A → Bool
  templates : List (String × String) := []
  laws : List Law := []
  pickAction : Option (M → Gen A) := none
  randomScenarios : Nat := 0
  shortest : Nat := 5
  longest : Nat := 35
  metadata : Json := .null
  chapters : List Chapter := []
  vocabulary : Option String := some file.compress

abbrev Rulebook := Book

namespace Book
variable {M A R N : Type}

variable [DecidableEq A]

def generate (book : Book M A R N) (pick : M → Gen A) (start : M)
    (seed lo hi : Nat) : List A := Gen.run (do
  let count := lo + (← Gen.below (max 1 (hi-lo)))
  let mut model := start
  let mut actions := #[]
  for _ in [:count] do
    let a ← pick model
    actions := actions.push a
    model := (book.perform model a).model
  return actions.toList) seed

def randomScripts (book : Book M A R N) : List (String × Array (Step A)) :=
  match book.pickAction with
  | none => []
  | some pick => (List.range book.randomScenarios).map fun i =>
    let actions := book.generate pick book.start i book.shortest book.longest
    (s!"random {i}",actions.toArray.map fun a => ⟨[a],true⟩)

def recordFrom (body : Scenario M A R N Unit) (start : M)
    (perform : M → A → Outcome M R N) (setup : A → Bool) :
    Except String (Array (Step A)) := do
  let paths ← (body.run {model := start, perform, setup}).run
  let (_,state) :: rest := paths | throw "empty scenario search"
  unless rest.all (·.2.steps == state.steps) do
    throw s!"after {state.steps.size} steps: what this scenario does after `together` depends on which step came first, so there is no one list of steps to replay"
  return state.steps

def record (book : Book M A R N) (body : Scenario M A R N Unit) :
    Except String (Array (Step A)) :=
  recordFrom body book.start book.perform book.isFixture

def check (book : Book M A R N) : IO Unit := do
  for (title, body) in book.scenarios do
    if let .error why := book.record body then throw (IO.userError s!"{title}: {why}")

def predict [ToJson A] [ToJson R] [ToJson N] (b : Book M A R N) (start : M)
    (step : Step A) (order : List Nat) : Seen × M := Id.run do
  let mut model := start
  let mut responses := Array.replicate step.actions.length Json.null
  let mut announcements := #[]
  for i in order do
    let some action := step.actions[i]? | continue
    let out := b.perform model action
    responses := responses.set! i (toJson out.returned)
    announcements := announcements ++ out.announced.toArray.map toJson
    model := out.model
  let views := fun m => b.observers.map fun v => (v.name,v.observe m)
  let one := match step.actions with | [a] => some (toJson a) | _ => none
  let result := if responses.size == 1 then responses[0]! else Json.arr responses
  return (⟨one,result,.arr announcements,views start,views model⟩,model)

def firstFailure (laws : List Law) (seen : Seen) : Option (String × Option String) :=
  laws.findSome? fun law =>
    match law.check seen with
    | .ok (some false) => some (law.title,none)
    | .error msg => some (law.title,some msg)
    | _ => none

-- Replay only the script, without calling the scenario a second time to
-- determine any of the response, observations or law results.
def exportJson [ToJson A] [ToJson R] [ToJson N] (book : Book M A R N) : IO Json := do
  let mut scripts := #[]
  let mut broken := false
  for (title, body) in book.scenarios do
    let mut model := book.start
    let mut steps := #[]
    for step in ← IO.ofExcept (book.record body) do
      let (seen,next) := book.predict model step (List.range step.actions.length)
      model := next
      let setup := step.actions.any book.isFixture
      let views := book.observers.filterMap fun v =>
        if v.slow && !step.thorough then none else
          some (Json.mkObj [("observer", v.name), ("view", v.observe model)])
      if !setup && (firstFailure book.laws seen).isSome then broken := true
      steps := steps.push (Json.mkObj [("actions",toJson step.actions), ("thorough",toJson step.thorough),
        ("setup",toJson setup), ("returned",seen.returned), ("announced",seen.announced),
        ("sightings",toJson views)])
    scripts := scripts.push (Json.mkObj [("name",title), ("steps",.arr steps)])
  return Json.mkObj [("vocabulary",book.file), ("scripts",.arr scripts), ("broken",toJson broken)]

open Identity

def report (book : Book M A R N) (step : Step A) (answer : Json) :
    Except String (Array Json × Option (Array Json) × Sightings) := do
  let count := step.actions.length
  let requested := book.observers.filter fun v => step.thorough || !v.slow
  let result ← readReport (requested.map (·.name)) answer
    (if count == 1 then "performed" else "performedTogether") (if count == 1 then none else some count)
  let replies ← if count == 1 then pure #[result.returned] else result.returned.getArr?
  return (replies,result.announced.getArr?.toOption,result.sightings)

def advanceBound [DecidableEq M] [ToJson R] [ToJson N] (book : Book M A R N)
    (run : String) (models : List (M × Bindings)) (step : Step A) (answer : Json) :
    Except String (List (M × Bindings)) := do
  let (replies,reported,seen) ← book.report step answer
  let count := step.actions.length
  let requested := book.observers.filter fun v => step.thorough || !v.slow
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

namespace Sugar
structure TaggedAction where
  declaration : Name
  short : Name
  inputs : List Name
  requestCtor : Option Name
  title : Option String
  isFixture : Bool

structure Declared where
  steps : Array TaggedAction
  model : Name
  action : Name
  perform : Name
  start : Name
  members : Array Name

initialize declaredExt : SimplePersistentEnvExtension Declared (Array Declared) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := Array.flatten
    addEntryFn := Array.push
  }
end Sugar

namespace Compiler
open Elab Command Meta

structure Mark where
  tag : Name
  decl : Name
  title : String
  targets : List Name := []
  note : String := ""
  hasTitle : Bool := false
deriving Inhabited

def Mark.template (m : Mark) : Option String := if m.hasTitle then some m.title else none

-- Lean supplies each imported module once, including shared dependencies.
initialize marks : SimplePersistentEnvExtension Mark (Array Mark) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := Array.flatten
    addEntryFn := Array.push
  }

initialize assemblies : EnvExtension (NameMap (Array Mark)) ←
  registerEnvExtension (pure {})

syntax (name := action) &"action" (ppSpace str)? : attr
syntax (name := fixture) &"fixture" (ppSpace str)? : attr
syntax (name := handler) &"handler" : attr
syntax (name := observer) &"observer" : attr
syntax (name := scenario) &"scenario" ppSpace str : attr
syntax (name := transition) &"transition" ppSpace str : attr
syntax (name := invariant) &"invariant" ppSpace str : attr
syntax (name := illustrates) &"illustrates" "[" ident,+ "]" : attr
syntax (name := rule) &"rule" ppSpace str : attr
syntax (name := evidence) &"evidence" ppSpace str : attr
syntax (name := entity) &"entity" ident : attr

syntax "chapter " str (" where " &"description" " := " str)? : command
elab_rules : command
| `(chapter $title:str $[where description := $desc:str]?) => do
  let name ← getCurrNamespace
  if name.isAnonymous then throwError "a chapter needs a namespace"
  if title.getString.trimAscii.isEmpty then throwErrorAt title "a chapter needs a title"
  if (marks.getState (← getEnv)).any (fun m => m.tag == `chapterMark && m.decl == name) then
    throwError "chapter `{name}` is already declared"
  let entry : Mark := { tag := `chapterMark, decl := name, title := title.getString,
                        note := (desc.map (·.getString)).getD "" }
  modifyEnv fun env => marks.addEntry env entry

private def validateStep (tag decl : Name) (title : String) : CoreM Unit := do
  let info ← getConstInfo decl
  let (signature, skip) ← match info with
    | .inductInfo family => do
      if tag == ``fixture then throwError "a fixture needs a setup function"
      unless isStructure (← getEnv) decl && family.numParams == 0 && family.levelParams.isEmpty do
        throwError "an action declaration needs a structure without parameters"
      pure ((← getConstInfo family.ctors.head!).type, 0)
    | _ => pure (info.type, 1)
  let mut t := signature
  let mut names := #[]
  while let .forallE key _ body _ := t.consumeMData do
    names := names.push key
    t := body
  let inputs := names.toList.drop skip
  let parts := title.splitOn "{"
  if parts.head!.contains '}' then throwError "unmatched closing brace in title"
  let keys ← parts.tail.mapM fun part => do
    let [key, _] := part.splitOn "}" | throwError "unbalanced braces in title"
    if key.isEmpty then throwError "empty placeholder in title"
    return key
  for key in keys do
    unless inputs.contains (Name.mkSimple key) do throwError "the title mentions an unknown input `{key}`"

private def predicateTags := [``rule, ``«invariant», ``transition]

def annotationRole (tag : Name) : Name :=
  if predicateTags.contains tag then `requirement
  else if [``action, ``fixture, ``handler].contains tag then `step
  else if tag == ``illustrates then `illustration
  else if tag == ``evidence then `proof
  else if tag == ``observer then `observer
  else if tag == ``scenario then `scenario
  else if ["value", "entity", "domain", "lifecycle", "relationship"].contains tag.getString! then `domain
  else tag

private def uniqueAnnotations (entries : Array Mark) (roles : List Name) : MetaM Unit := do
  let mut seen : Std.HashSet (Name × Name) := {}
  for entry in entries do
    let role := annotationRole entry.tag
    unless roles.contains role do continue
    let keys := if entry.tag == ``handler then [(role,entry.decl), (`handler,entry.targets.head!)]
                else [(role,entry.decl)]
    for key in keys do
      if seen.contains key then throwError "conflicting {key.1} annotations for `{key.2}`"
      seen := seen.insert key

private def validatePredicate (tag decl : Name) : CoreM Unit := do
  let .defnInfo d ← getConstInfo decl | throwError "expected a definition"
  unless d.levelParams.isEmpty do throwError "expected fixed types"
  let arity := if tag == ``«invariant» then 1 else 2
  let mut result := d.type
  for _ in [:arity] do
    let .forallE _ domain rest .default := result | throwError "expected {arity} explicit inputs"
    if domain.hasLooseBVars then throwError "expected fixed input types"
    if tag == ``transition && !(← (isDefEq domain d.type.bindingDomain!).run') then
      throwError "expected the same view type"
    result := rest
  unless result == mkSort .zero do throwError "expected {arity} inputs and a Prop result"

partial def conclusions (targets : List Name) (e : Expr) : List Name :=
  match e.consumeMData with
  | .forallE _ _ body _ => conclusions targets body
  | .letE _ _ value body _ => conclusions targets (body.instantiate1 value)
  | term =>
    if term.isAppOfArity ``And 2 then
      conclusions targets term.appFn!.appArg! ++ conclusions targets term.appArg!
    else term.getAppFn.constName?.toList.filter targets.contains

private def scenarioError {M A R N : Type} [DecidableEq A] (body : Scenario M A R N Unit)
    (start : M) (perform : M → A → Outcome M R N) (setup : A → Bool) : Option String :=
  match Book.recordFrom body start perform setup with
  | .error msg => some msg
  | .ok _ => none

private unsafe def evaluateScenario (decl : Name) : CoreM (Option String) := MetaM.run' do
  for d in Sugar.declaredExt.getState (← getEnv) do
    let call ← try
      mkAppM ``scenarioError #[mkConst decl, mkConst d.start, mkConst d.perform,
        mkConst (d.action.getPrefix ++ `isFixture)]
    catch _ => continue
    return ← evalExpr (Option String) (← inferType call) call
  throwError "`@[scenario]` goes on a definition of type `Scenario Unit`"

@[implemented_by evaluateScenario]
private opaque checkScenario (decl : Name) : CoreM (Option String)

private partial def hasBodyError (env : Environment) (name : Name) : StateM NameSet Bool := do
  if (env.getModuleIdxFor? name).isSome || (← get).contains name then return false
  modify (·.insert name)
  let some info := env.find? name | return false
  let some value := info.value? true | return false
  if value.hasSyntheticSorry then return true
  value.getUsedConstants.anyM (hasBodyError env)

initialize
  for tag in [``action, ``fixture, ``handler, ``observer, ``scenario, ``transition, ``«invariant»,
      ``illustrates, ``rule, ``evidence] do
    registerBuiltinAttribute {
      name := Name.mkSimple tag.getString!
      descr := "single-book declaration"
      applicationTime := if [``scenario, ``illustrates].contains tag then .afterCompilation else .afterTypeChecking
      add := fun decl stx scope => do
        unless scope == .global do throwError "expected global declaration"
        let literal := stx.getArgs.findSome? fun arg =>
          arg.isStrLit? <|> arg.getArgs.findSome? Syntax.isStrLit?
        let title := literal.getD ""
        let mut targets := []
        let prior := marks.getState (← getEnv)
        if tag == ``scenario then
          if Id.run ((hasBodyError (← getEnv) decl).run' {}) then return
          if let some error ← checkScenario decl then
            throwError "the rules do not meet the scenario \"{title}\"\n{error}"
        if [``observer, ``scenario].contains tag &&
            prior.any (fun m => m.decl == decl && annotationRole m.tag == annotationRole tag) then
          throwError "conflicting {annotationRole tag} annotations for `{decl}`"
        if predicateTags.contains tag then
          if title.trimAscii.isEmpty then throwError "expected a nonblank title"
          if prior.any (fun m => m.decl == decl && predicateTags.contains m.tag) then
            throwError "already tagged as a requirement"
          validatePredicate tag decl
        if [``action, ``fixture, ``handler].contains tag then
          let conflict := prior.any (fun m => m.decl == decl && annotationRole m.tag == `step)
          if tag == ``handler then
            let .defnInfo fn ← getConstInfo decl | throwError "a handler must be a definition"
            let .forallE _ _ (.forallE _ (.const request _) _ .default) .default := fn.type
              | throwError "a handler takes the model and an `@[action]` request"
            unless isStructure (← getEnv) request && prior.any (fun m => m.decl == request && m.tag == ``action) do
              throwError "`{request}` must be a structure tagged `@[action]`"
            if conflict then throwError "a handler cannot also be a scenario step"
            if prior.any (fun m => m.tag == ``handler && m.targets.contains request) then
              throwError "`{request}` already has a handler"
            targets := [request]
          else
            if conflict then throwError "a declaration cannot have multiple step or handler roles"
            validateStep tag decl title
        if tag == ``illustrates then
          unless prior.any (fun m => m.decl == decl && m.tag == ``scenario) do
            throwError "put illustrates after scenario"
          if prior.any (fun m => m.decl == decl && m.tag == tag) then throwError "already annotated"
          for id in stx[2].getSepArgs do
            let target ← resolveGlobalConstNoOverload id
            unless prior.any (fun m => m.decl == target && predicateTags.contains m.tag) do
              throwErrorAt id "expected a rule or law"
            targets := targets ++ [target]
        if tag == ``evidence then
          let .thmInfo proof ← getConstInfo decl | throwError "expected theorem"
          if title.trimAscii.isEmpty then throwError "expected a nonblank proof title"
          if prior.any (fun m => m.decl == decl && m.tag == tag) then throwError "already tagged as evidence"
          let known := prior.toList.filterMap fun m => if predicateTags.contains m.tag then some m.decl else none
          if (conclusions known proof.type).isEmpty then throwError "the theorem must conclude a rule or law"
          for ax in ← collectAxioms decl do
            unless [``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unsupported axiom"
        modifyEnv fun env => marks.addEntry env ⟨tag,decl,title,targets,"",literal.isSome⟩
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
      let key := match binding.userName with
        | .str _ name => name
        | _ => ""
      return (key,binding.type)
    return (fields, ← whnfR result)

private def stepResult (name : Name) (handler : Bool) : MetaM Expr := do
  let type := (← getConstInfo name).type
  forallTelescope type fun args result => do
    let some arg := args[0]? | throwError "missing model"
    let b ← arg.fvarId!.getDecl
    unless b.binderInfo == .default do throwError "the model must be explicit"
    let model := b.type.consumeMData
    unless model.isConst do throwError "expected a named model"
    let ret ← whnfR result
    unless ret.isAppOfArity ``Outcome 3 do throwError "expected Outcome"
    let parts := ret.getAppArgs
    unless ← isDefEq model parts[0]! do throwError "expected the same model for input and outcome"
    if handler && args.size != 2 then throwError "handler arity"
    return mkApp3 ret.getAppFn model parts[1]! parts[2]!

def render (e : Expr) : MetaM String := do
  withOptions (fun options => options.setBool `pp.fullNames true) do
    return (← ppExpr e).pretty

structure Operation where
  name : String
  input : Fields
  call : String
  setup : Bool
  result : Expr
  binders : String
deriving Inhabited

-- A name is data in the vocabulary but may be a keyword when parsed as Lean source.
private def asBinder (key : String) : String := "«" ++ key ++ "»"

private def arguments (fields : Fields) : String :=
  String.intercalate " " (fields.map (asBinder ·.1))

-- Each line from initials.py pairs one non-ASCII scalar with its full lowercase spelling.
private def initials : Std.HashMap Char (List Char) :=
  ((include_str "initials.txt").splitOn "\n").foldl (fun pairs line =>
    match line.trimAscii.toString.toList with
    | first :: lower => pairs.insert first lower
    | [] => pairs) {}

def requestStep (name : String) : String :=
  match name.toList with
  | c :: tail => String.ofList (initials.getD c [c.toLower] ++ tail)
  | [] => name

-- Render defaults while earlier parameters still have their original names.
-- The vocabulary needs only the underlying types, never the default expressions.
private def stepInputs (decl : Name) (request : Bool) : MetaM (Fields × String) := do
  forallTelescope (← getConstInfo decl).type fun args _ => do
    let mut fields := []
    let mut binders := []
    for arg in args, i in [:args.size] do
      let b ← arg.fvarId!.getDecl
      unless b.binderInfo == .default do throwError "step inputs must be explicit"
      if !request && i == 0 then continue
      if b.userName.hasMacroScopes then throwError "every step input needs a name"
      let .str _ key := b.userName | throwError "every step input needs a name"
      let ty := b.type.consumeTypeAnnotations
      if ty.hasFVar then throwError "every step input needs a fixed type"
      if !request && b.type.containsFVar args[0]!.fvarId! then
        throwError "an input default cannot read the model"
      fields := (key,ty) :: fields
      binders := s!"({asBinder key} : {← render b.type})" :: binders
    unless (fields.map Prod.fst).Nodup do throwError "step inputs must have distinct names"
    return (fields.reverse, String.intercalate " " binders.reverse)

def operations (all : Array Mark) : MetaM (Array Operation) := do
  let handlers := all.filter (·.tag == ``handler)
  let mut ops := #[]
  for step in all do
    unless [``action,``fixture].contains step.tag do continue
    let name := step.decl.getString!
    let setup := step.tag == ``fixture
    let op ← if isStructure (← getEnv) step.decl then do
        if setup then throwError "a fixture must be a function"
        let #[h] := handlers.filter (·.targets.contains step.decl)
          | throwError "expected exactly one handler for {name}"
        let ret ← stepResult h.decl true
        let ctor := (← getConstInfoInduct step.decl).ctors.head!
        let (fields,binders) ← stepInputs ctor true
        let values := arguments fields
        pure (Operation.mk (requestStep name) fields s!"{h.decl} __prior ({ctor} {values})" false ret binders)
      else do
        let ret ← stepResult step.decl false
        let (fields,binders) ← stepInputs step.decl false
        let values := arguments fields
        pure (Operation.mk name fields s!"{step.decl} __prior {values}" setup ret binders)
    ops := ops.push op
  return ops

syntax (docComment)? "declare_actions" (&"starting" &"from" term)? : command

elab_rules : command
| `($[$_doc:docComment]? declare_actions $[starting from $initial]?) => do
  let all := marks.getState (← getEnv)
  liftTermElabM (uniqueAnnotations all [`step])
  let sets := Sugar.declaredExt.getState (← getEnv)
  let models := sets.map (·.model)
  let tagged := all.filter fun m => [``action,``fixture].contains m.tag
  let pending := (tagged.zip (← liftTermElabM (operations all))).filter fun (_,op) =>
    !models.contains op.result.getAppArgs[0]!.constName!
  let sources := pending.map Prod.fst
  let ops := pending.map Prod.snd
  let some first := ops[0]? | throwError "no actions"
  unless (ops.toList.map (·.name)).Nodup do throwError "the steps must have distinct names"
  let #[model,reply,notice] := first.result.getAppArgs | throwError "expected outcome"
  if ops.any (fun op => op.result.getAppArgs[0]! != model) then throwError "different models"
  let m ← liftTermElabM (render model)
  let r ← liftTermElabM (render reply)
  let n ← liftTermElabM (render notice)
  let mut cases := "inductive Action where\n"
  let mut dispatch := s!"def perform (__prior : {m}) : Action → Reglur.Outcome {m} ({r}) ({n})\n"
  let mut setup := "def isFixture : Action → Bool\n"
  let mut steps := #[]
  for op in ops do
    unless ← liftTermElabM (isDefEq op.result first.result) do throwError "inconsistent outcome"
    let args := op.binders
    let ctor := asBinder op.name
    let pattern := "." ++ ctor ++ " " ++ arguments op.input
    cases := cases ++ s!"  | {ctor} {args}\n"
    dispatch := dispatch ++ s!"  | {pattern} => {op.call}\n"
    setup := setup ++ s!"  | .{ctor} .. => {op.setup}\n"
    steps := steps.push ("def " ++ ctor ++ " {X : Type} [Reglur.Scenario.Consume (" ++ r ++
      ") X] " ++ args ++ " : Scenario X := Reglur.Scenario.issue (" ++ pattern ++ ")")
  emit (cases ++ "deriving DecidableEq, Repr, Inhabited")
  emit dispatch
  emit setup
  emit s!"abbrev Scenario := Reglur.Scenario {m} Action ({r}) ({n})"
  let start := initial.bind (·.raw.reprint)
  let root ← getCurrNamespace
  let fresh := model.constName! ++ `fresh
  emit s!"def _root_.{fresh} : {m} := {start.getD "{}"}"
  for step in steps do emit step
  let members := sources ++ all.filter fun h =>
    h.tag == ``handler && sources.any (fun s => h.targets.contains s.decl)
  let env ← getEnv
  let descriptors := (sources.zip ops).map fun (source,op) =>
    let ctor := if isStructure env source.decl then some (source.decl ++ `mk) else none
    let title := source.template
    Sugar.TaggedAction.mk source.decl (Name.mkSimple op.name) (op.input.map (Name.mkSimple ·.1)) ctor title op.setup
  let entry : Sugar.Declared :=
    ⟨descriptors,model.constName!,root ++ `Action,root ++ `perform,fresh,members.map (·.decl)⟩
  modifyEnv fun env => Sugar.declaredExt.addEntry env entry

structure Schema where
  types : Json := Json.mkObj []
  instances : List (String × Expr) := []
  alternatives : List (String × List (List String)) := []
  dependencies : List (String × Array Expr) := []

def field (key : String) (shape : Json) : MetaM Json := do
  if key.isEmpty || key.endsWith "?" then throwError "invalid wire field {key}"
  return Json.mkObj [("name",key),("type",shape)]

private partial def typeLabel (t : Expr) : MetaM String := do
  let t ← whnfR t
  let some head := t.getAppFn.constName? | throwError "unsupported driver type {t}"
  if !t.isApp then return head.getString!
  let args ← t.getAppArgs.toList.mapM fun arg => do
    let kind ← whnfR (← inferType arg)
    if kind.isForall then
      let some n := (← whnfR arg).getAppFn.constName? | throwError "expected a named type constructor in {t}"
      let .inductInfo family ← getConstInfo n | throwError "expected a named type constructor in {t}"
      let typesOnly ← forallTelescope kind fun xs body => do
        let domains ← xs.mapM inferType
        return body.isSort && domains.all Expr.isSort
      if family.numIndices > 0 || !typesOnly then
        throwError "expected an unindexed type constructor taking types in {t}"
    else unless kind.isSort do throwError "value parameters in {t}"
    typeLabel arg
  return head.getString! ++ "Of" ++ String.join args

partial def describe (type : Expr) : StateT Schema MetaM Json := do
  let type ← whnfR type
  let some name := type.getAppFn.constName? | throwError "a function is not driver data: {type}"
  if [``Nat,``Int,``String,``Bool].contains name then return .str name.getString!.toLower
  if name == ``Silent then return .null
  if name == ``OwnName then return .str "string"
  if name == ``Handle then
    let .lit (.strVal kind) ← whnf type.appArg!
      | throwError "the kind of a handle must be written out as text, as in `Reglur.Handle \"booking\"`"
    return Json.mkObj [("handle",kind)]
  if [``Array,``List,``Option].contains name then
    let child ← describe (← whnfR type.appArg!)
    if name == ``Option && (child.getObjVal? "option").isOk then
      throwError "adjacent options are ambiguous on the wire"
    return Json.mkObj [(if name == ``Option then "option" else "list", child)]
  let .inductInfo info ← getConstInfo name | throwError "expected a record or choice"
  if info.numIndices != 0 then throwError "indexed driver type {type}"
  let label ← typeLabel type
  let ref := Json.mkObj [("ref",label)]
  if let some previous := (← get).instances.lookup label then
    unless ← isDefEq previous type do throwError "two different types share {label}"
    return ref
  modify fun s => {s with instances := (label,type) :: s.instances}
  let mut cases := #[]
  let mut alternatives := []
  let mut parts := #[]
  for ctor in info.ctors do
    let applied := mkAppN (mkConst ctor type.getAppFn.constLevels!) type.getAppArgs
    let columns ← forallTelescope (← inferType applied) fun args _ => args.mapM fun arg => do
      let binder ← arg.fvarId!.getDecl
      return (← field binder.userName.getString! (← describe binder.type), binder.type)
    let fields := columns.map Prod.fst
    parts := parts ++ columns.map Prod.snd
    alternatives := (fields.toList.filterMap fun f =>
      ((f.getObjValD "type").getObjValAs? String "ref").toOption) :: alternatives
    cases := cases.push (Json.mkObj [("name",ctor.getString!),("fields",toJson fields)])
  let entry := if isStructure (← getEnv) name then
      Json.mkObj [("record",cases[0]!.getObjValD "fields")]
    else Json.mkObj [("choice",.arr cases)]
  modify fun s => {s with
    types := s.types.setObjVal! label entry
    alternatives := (label,alternatives) :: s.alternatives
    dependencies := (label,parts) :: s.dependencies}
  return ref

def schema (title : String) (ops : Array Operation) (views : Array Mark) : StateT Schema MetaM Json := do
  let actions ← ops.mapM fun op => do
    let inputs ← op.input.mapM fun (key,t) => do
      field key (← describe t)
    let item := Json.mkObj [("name",op.name),("inputs",toJson inputs)]
    return if op.setup then item.setObjVal! "fixture" (.bool true) else item
  let #[_,r,n] := ops[0]!.result.getAppArgs | throwError "expected outcome"
  let response ← describe r
  let notice ← describe n
  let mut codes : List String := []
  let mut names : List String := []
  let mut observers := #[]
  for v in views do
    let t ← whnfR (← whnfR (← getConstInfo v.decl).type).appArg!
    let .lit (.strVal display) ← whnf (← mkAppM ``Observer.name #[mkConst v.decl])
      | throwError "the observer name must be written out as text"
    if display.trimAscii.isEmpty then throwError "an observer needs a nonblank display name"
    if codes.contains v.decl.getString! then throwError "duplicate observer name"
    if names.contains display then throwError "duplicate observer display name"
    let flag ← whnf (← mkAppM ``Observer.slow #[mkConst v.decl])
    unless flag.isConstOf ``Bool.true || flag.isConstOf ``Bool.false do
      throwError "the slow flag must reduce to true or false"
    names := display :: names
    codes := v.decl.getString! :: codes
    let some record := t.getAppFn.constName? | throwError "expected observer structure"
    unless isStructure (← getEnv) record do throwError "expected observer structure"
    observers := observers.push (Json.mkObj [("name",v.decl.getString!),("view",← describe t)])
  let mut missing := (← get).alternatives
  while !missing.isEmpty do
    let blocked := missing.filter fun (_,cases) =>
      cases.all fun deps => deps.any fun dep => missing.any (·.1 == dep)
    if blocked.length == missing.length then
      let required := blocked.filter (!·.2.isEmpty)
      if required.isEmpty then break
      throwError "no finite value for {required.map Prod.fst}"
    missing := blocked
  return Json.mkObj [("rulebook",title),("reglur",toJson (1 : Nat)),("types",(← get).types),
    ("returned",response),("announced",notice),("actions",.arr actions),("observers",.arr observers)]

def complete {M : Type} (text : String) (views : List (View M)) : Json := Id.run do
  let file := (Json.parse text).toOption.get!
  let observers := (file.getObjValD "observers").getArr?.toOption.get!
  let entries := views.zipWith (fun v j =>
    (j.setObjVal! "shownAs" v.name).setObjVal! "slow" (toJson v.slow)) observers.toList
  let body := file.setObjVal! "observers" (toJson entries)
  return body.setObjVal! "fingerprint" (.str (toString (hash body.compress)))

private def selections (ids : Array Ident) (tags : List Name)
    (compile : Mark → MetaM Expr) : MetaM (Array Expr) := do
  let all := marks.getState (← getEnv)
  let mut seen : NameSet := {}
  let mut result := #[]
  for id in ids do
    let name ← Elab.realizeGlobalConstNoOverloadWithInfo id
    withRef id <| uniqueAnnotations (all.filter (·.decl == name)) [`requirement]
    let some m := all.find? (fun m => m.decl == name && tags.contains m.tag)
      | throwErrorAt id "wrong requirement annotation"
    if seen.contains name then throwErrorAt id "already selected"
    seen := seen.insert name
    let item ← withRef id (compile m)
    if let some previous := result[0]? then
      unless ← isDefEq (← inferType previous) (← inferType item) do
        throwErrorAt id "expected the same input and answer types"
    result := result.push item
  return result

private def decision (decl : Name) : MetaM Expr := do
  let .defnInfo d ← getConstInfo decl | throwError "expected a definition"
  forallTelescope d.type fun args _ => do
    let body := (mkAppN d.value args).headBeta
    mkLambdaFVars args (← mkDecide body)

elab "rules_for% " "[" ids:ident,+ "]" : term => do
  let items ← selections ids.getElems [``rule] fun m => do
    let permits ← decision m.decl
    mkAppM ``Rule.mk #[toExpr m.decl,toExpr m.title,permits]
  let list ← mkListLit (← inferType items[0]!) items.toList
  mkAppM ``Rules.mk #[list]

elab "laws_for% " o:term:max " [" ids:ident,+ "]" : term => do
  let observer ← Elab.Term.elabTermAndSynthesize o none
  let_expr Observer _ view := ← whnf (← inferType observer) | throwErrorAt o "expected a Reglur.Observer"
  let items ← selections ids.getElems [``transition,``«invariant»] fun m => do
    unless ← isDefEq view (← getConstInfo m.decl).type.bindingDomain! do
      throwError "wrong view type for observer"
    let adapter := if m.tag == ``transition then ``changeLaw else ``stateLaw
    let check ← mkAppM adapter #[observer, toExpr m.title, ← decision m.decl]
    mkAppM ``Law.fromDeclaration #[toExpr m.decl, check]
  mkListLit (mkConst ``Law) items.toList

private def selectedMarks (root : Name) (chosen : Sugar.Declared) : MetaM (Array Mark) := do
  let all := marks.getState (← getEnv)
  uniqueAnnotations (all.filter (root.isPrefixOf ·.decl)) [`requirement, `proof, `domain]
  -- The consumer can reach a shared module earlier than the action module did.
  -- Preserve the order of the already generated constructors.
  let steps ← chosen.members.mapM fun name => do
    let some m := all.find? (fun m => m.decl == name && [``action,``fixture,``handler].contains m.tag)
      | throwError "missing step {name}"
    return m
  let some first := (← operations steps)[0]? | throwError "no actions"
  let #[model,reply,notice] := first.result.getAppArgs | throwError "expected outcome"
  let scenarioType := mkAppN (mkConst ``Reglur.Scenario)
    #[model,mkConst chosen.action,reply,notice,mkConst ``Unit]
  let mut selected := steps
  for m in all do
    if [``action,``fixture,``handler].contains m.tag then continue
    else if m.tag == ``observer then
      let_expr Observer observed _ := ← whnfR (← getConstInfo m.decl).type | throwError "expected observer"
      unless ← isDefEq observed model do continue
    else if m.tag == ``scenario || m.tag == ``illustrates then
      unless ← isDefEq (← getConstInfo m.decl).type scenarioType do continue
    else if m.tag == `chapterMark && (!root.isPrefixOf m.decl || m.decl == root) then continue
    selected := selected.push m
  uniqueAnnotations selected [`observer, `scenario, `illustration]
  return selected

private def canEncode (t : Expr) : CommandElabM Bool :=
  liftTermElabM do return (← synthInstance? (← mkAppM ``ToJson #[t])).isSome

-- Generate a match from the completed schema. No generic ToJson constraint
-- on α alone can encode an abstract F α.
private def encoderBody (t : Expr) (entry : Json) (value : Ident) : CommandElabM Term := do
  let some name := t.getAppFn.constName? | throwError "expected named type"
  let info ← getConstInfoInduct name
  let mut arms := #[]
  for ctor in info.ctors, i in [:info.ctors.length] do
    let record := (entry.getObjVal? "record").isOk
    let fields := if record then entry.getObjValD "record" else
      ((entry.getObjValD "choice").getArr?.toOption.get![i]!).getObjValD "fields"
    let mut args := #[]
    let mut pairs := #[]
    for f in fields.getArr?.toOption.get! do
      let key := (f.getObjValD "name").getStr?.toOption.get!
      let arg := mkIdent (← liftCoreM (mkFreshUserName `field))
      args := args.push arg
      pairs := pairs.push (← `(($(quote key), Lean.toJson $arg)))
    let tag := quote ctor.getString!
    let obj ← `(Lean.Json.mkObj [$pairs,*])
    let value ← if record then pure obj else if args.isEmpty then `(Lean.Json.str $tag)
      else `(Lean.Json.mkObj [($tag, $obj)])
    arms := arms.push (← `(Lean.Parser.Term.matchAltExpr| | $(mkCIdent ctor) $args* => $value))
  `(match ($value:ident) with $arms:matchAlt*)

private def emitEncoders (state : Schema) (types : Array (String × Expr)) : CommandElabM Unit := do
  let writers ← types.mapM fun (label,t) => do
    let target ← liftTermElabM (PrettyPrinter.delab t)
    let fn := mkIdent (← liftCoreM (mkFreshUserName `writeValue))
    return (label,t,target,fn)
  let defs ← writers.mapM fun (label,t,target,fn) => do
    let x := mkIdent (← liftCoreM (mkFreshUserName `item))
    let mut body ← encoderBody t (state.types.getObjValD label) x
    for (_,_,ty,writer) in writers do
      body ← `(letI : Lean.ToJson $ty := ⟨$writer⟩; $body)
    `(private partial def $fn ($x : $target) : Lean.Json := $body)
  elabCommand (← `(mutual
    $defs:command*
  end))
  for (_,_,target,fn) in writers do
    elabCommand (← `(instance : Lean.ToJson $target := ⟨$fn⟩))

-- Build encoder dependencies from the completed schema. Unlike storage
-- dependencies, these still cross a list edge.
private partial def collectEncoders (state : Schema) (t : Expr) :
    StateT (Std.HashMap String (List String)) CommandElabM (Option String) := do
  if ← canEncode t then return none
  let t ← liftTermElabM (whnfR t)
  if [``Array, ``List, ``Option].any t.getAppFn.isConstOf then
    return ← collectEncoders state t.appArg!
  let label ← liftTermElabM (typeLabel t)
  unless (← get).contains label do
    let some parts := state.dependencies.lookup label | throwError "no JSON encoder for {t}"
    modify (·.insert label [])
    let children ← parts.toList.filterMapM (collectEncoders state)
    modify (·.insert label children)
  return some label

private def provideEncoder (state : Schema) (t : Expr) : CommandElabM Unit := do
  let (some root, edges) ← (collectEncoders state t).run {} | return
  for group in SCC.scc [root] (edges.getD · []) do
    let mut missing := group.map fun key => (key,(state.instances.lookup key).get!)
    for label in group do
      let others := missing.filter (·.1 != label)
      let supplied ← liftTermElabM do
        let assumptions := others.toArray.map fun (_,ty) =>
          (`writer, BinderInfo.instImplicit, fun _ => mkAppM ``ToJson #[ty])
        withLocalDecls assumptions fun _ => do
          let goal ← mkAppM ``ToJson #[(state.instances.lookup label).get!]
          return (← synthInstance? goal).isSome
      if supplied then missing := others
    if missing.isEmpty then continue
    if let [(_, .const name _)] := missing then
      if (← getConstInfoInduct name).all.length == 1 then
        emit s!"deriving instance Lean.ToJson for {name}"
        continue
    emitEncoders state missing.toArray

syntax bookOption := ident " := " term

elab "book_options% " "[" entries:bookOption,* "]" base:term : term <= ty => do
  let #[model, action, _, _] := ty.getAppArgs | throwUnsupportedSyntax
  let mut checked := #[]
  for entry in entries.getElems do
    let `(bookOption| $key:ident := $value) := entry | throwUnsupportedSyntax
    let expected ← match key.getId with
      | `laws => mkAppM ``List #[mkConst ``Law]
      | `pickAction => mkAppM ``Option #[← mkArrow model (← mkAppM ``Gen #[action])]
      | _ => pure (mkConst ``Nat)
    let item ← Elab.Term.elabTermEnsuringType value expected
    Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let resolved ← Elab.Term.exprToSyntax (← instantiateMVars item)
    checked := checked.push (← `(Lean.Parser.Term.structInstField| $key:ident := $resolved))
  if checked.isEmpty then Elab.Term.elabTerm base ty
  else Elab.Term.elabTerm (← `({ ($base : $(← Elab.Term.exprToSyntax ty)) with $checked:structInstField,* })) ty

syntax (docComment)? "declare_rulebook " str (" where" manyIndent(bookOption))? : command

elab_rules : command
| `($[$doc:docComment]? declare_rulebook $title:str $[where $options*]?) => do
  let root ← getCurrNamespace
  let sets := Sugar.declaredExt.getState (← getEnv)
  if sets.isEmpty then throwError "no actions are declared"
  let some declared := sets.find? (·.action == root ++ `Action) <|> (if sets.size == 1 then sets[0]? else none)
    | throwError "more than one set of actions"
  if (← getEnv).contains (root ++ `rulebook) then throwError "rulebook already declared"
  let mut assigned := [`name, `catalog, `title, `chapters, `start, `perform, `isFixture,
                       `observers, `scenarios, `vocabulary]
  let fields := options.getD #[]
  for option in fields do
    let `(bookOption| $key:ident := $_) := option | throwUnsupportedSyntax
    if assigned.contains key.getId then throwErrorAt key "field `{key}` already specified"
    unless [`laws, `pickAction, `shortest, `longest, `randomScenarios].contains key.getId do
      throwErrorAt key "unknown rulebook field `{key}`"
    assigned := key.getId :: assigned
  let all ← liftTermElabM (selectedMarks root declared)
  let ops ← liftTermElabM (operations all)
  if ops.isEmpty then throwError "no actions"
  let views := all.filter (·.tag == ``observer)
  let (file,state) ← liftTermElabM ((schema title.getString ops views).run {})
  let #[m,r,n] := ops[0]!.result.getAppArgs | throwError "expected outcome"
  let action := mkConst declared.action
  unless ← canEncode action do
    for op in ops do
      for (_,t) in op.input do provideEncoder state t
    -- A conditional Action instance can now resolve through its inputs.
    unless ← canEncode action do
      emit s!"deriving instance Lean.ToJson for {declared.action}"
  provideEncoder state r
  provideEncoder state n
  for v in views do
    let ty ← liftTermElabM (whnfR (← getConstInfo v.decl).type)
    provideEncoder state ty.appArg!
  let mut chapterNames : NameSet := {}
  for m in all do
    if m.tag == `chapterMark then
      if chapterNames.contains m.decl then throwError "duplicate chapter {m.decl}"
      chapterNames := chapterNames.insert m.decl
  for m in all do
    if m.tag == ``illustrates && !m.targets.all (root.isPrefixOf ·) then
      throwError "illustration outside the book"
  let model ← liftTermElabM (render m)
  let reply ← liftTermElabM (render r)
  let notices ← liftTermElabM (render n)
  let viewList := views.toList.map fun v => s!"Reglur.view {v.decl}"
  let scripts ← (all.filter (·.tag == ``scenario)).mapM fun s =>
    `(($(quote s.title), $(mkIdent s.decl)))
  emit s!"def observed : List (Reglur.View {model}) := [{String.intercalate "," viewList}]"
  modifyEnv fun env => assemblies.modifyState env (·.insert root all)
  let parse : String → CommandElabM Term := fun text => do
    match Parser.runParserCategory (← getEnv) `term text with
    | .error msg => throwError "{msg}"
    | .ok stx => pure (⟨stx⟩ : Term)
  let type ← parse s!"Reglur.Book {model} {declared.action} ({reply}) ({notices})"
  let publish := (← getEnv).contains `Reglur.Publication.bookData
  let data ← if publish then parse "book_data%" else `(.null)
  let chapters ← if publish then parse "book_chapters%" else `([])
  let observed := mkIdent (root ++ `observed)
  let fixture := mkIdent (declared.action.getPrefix ++ `isFixture)
  let templates := declared.steps.toList.filterMap fun s => s.title.map (s.short.getString!, ·)
  elabCommand (← `($[$doc:docComment]? def $(mkIdent `rulebook) : $type := book_options% [$fields:bookOption,*] {
    file := Reglur.Compiler.complete $(quote file.compress) $observed
    start := $(mkIdent declared.start)
    perform := $(mkIdent declared.perform)
    observers := $observed
    scenarios := [$scripts,*]
    isFixture := $fixture
    templates := $(quote templates)
    metadata := $data
    chapters := $chapters }))

end Compiler
end Reglur
