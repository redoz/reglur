import Second

namespace Reglur

structure Lifecycle (State : Type) where
  initial : State
  terminal : List State
  transitions : List (State × State)

structure Effect (View Returned : Type) where
  returned : Returned
  after : View

namespace Compiler
open Lean Meta Elab

syntax (name := value) &"value" : attr
syntax (name := domain) &"domain" : attr
syntax (name := lifecycle) &"lifecycle" ident : attr
syntax direction := "(" &"per" ident " := " "." ident num* ")"
syntax (name := relationship) &"relationship" (("." ident) <|> (direction direction)) : attr

private def bound (s : Syntax) : CoreM Json := do
  let numbers := s[6].getArgs.toList.filterMap Syntax.isNatLit?
  let (lo,hi) ← match s[5].getId.toString, numbers with
    | "any", [] => pure (0,none)
    | "exactly", [n] => pure (n,some n)
    | "atLeast", [n] => pure (n,none)
    | "atMost", [n] => pure (0,some n)
    | "between", [a,b] => pure (a,some b)
    | _, _ => throwError "expected a cardinality"
  if hi.any (· < lo) then throwError "impossible cardinality"
  return Json.mkObj [("min",toJson lo),("max",toJson hi)]

initialize
  for tag in [``value,``domain,``lifecycle,``relationship] do
    registerBuiltinAttribute {
      name := .mkSimple tag.getString!
      descr := "describe the domain"
      add := fun decl stx scope => do
        unless scope == .global do throwError "expected global declaration"
        let mut targets := []
        let mut note := ""
        if tag == ``lifecycle then targets := [← resolveGlobalConstNoOverload stx[1]]
        if tag == ``relationship then
          let pair := stx[1]
          if pair[0].isAtom then
            unless pair[1].getId == `manyToOne do throwError "unknown cardinality"
            note := "[{\"min\":1,\"max\":1},{\"min\":0,\"max\":null}]"
          else
            targets := [pair[0][2].getId,pair[1][2].getId]
            note := (toJson [← bound pair[0],← bound pair[1]]).compress
        modifyEnv fun env => marks.modifyState env (·.push ⟨tag,decl,"",targets,note⟩)
    }

private partial def listItems (e : Expr) : MetaM (List Expr) := do
  let e ← whnf e
  if e.isAppOf ``List.nil then return []
  let_expr List.cons _ a rest := e | throwError "expected a closed list"
  return a :: (← listItems rest)

private def graph (m : Mark) (entities : List Name) : MetaM Json := do
  let [field] := m.targets | throwError "missing lifecycle field"
  let entity := field.getPrefix
  unless entities.contains entity && (← getProjectionFnInfo? field).isSome do
    throwError "expected an entity field"
  let state := (← signature field).2
  let some type := state.constName? | throwError "expected enumeration"
  let states := (← getConstInfoInduct type).ctors
  for ctor in states do
    unless (← getConstInfoCtor ctor).numFields == 0 do throwError "expected enumeration"
  let d ← getConstInfo m.decl
  unless d.type == mkApp (mkConst ``Lifecycle) state do throwError "wrong lifecycle state"
  let_expr Lifecycle.mk _ start ends moves := (← whnf (mkConst m.decl)) | throwError "expected lifecycle"
  let label := fun (e : Expr) => do
    let some n := (← whnf e).constName? | throwError "expected constant state"
    unless states.contains n do throwError "unknown state"
    pure n.getString!
  let initial ← label start
  let terminal ← (← listItems ends).mapM label
  let edges ← (← listItems moves).mapM fun e => do
    let_expr Prod.mk _ _ a b := (← whnf e) | throwError "expected edge"
    return (← label a,← label b)
  let mut reached := [initial]
  for _ in states do
    for (a,b) in edges do
      if reached.contains a && !reached.contains b then reached := b :: reached
  for n in states.map Name.getString! do
    unless reached.contains n do throwError "unreachable state {n}"
    if terminal.contains n == edges.any (·.1 == n) then throwError "wrong terminal states"
  return Json.mkObj [("entity",entity.toString),("field",field.getString!),("stateType",type.toString),
    ("initial",initial),("terminal",toJson terminal),("edges",toJson edges)]

def domainFields (entries : List Mark) (m : Mark) : MetaM Json := do
  let env ← getEnv
  let entities := (entries.filter (·.tag == ``entity)).map (·.decl)
  let id := m.decl
  if m.tag == ``lifecycle then return ← graph m entities
  if m.tag == ``relationship then
    let d ← getConstInfo id
    let .forallE a (.const src _) (.forallE b (.const dst _) (.sort .zero) .default) .default := d.type
      | throwError "expected a binary predicate"
    unless entities.contains src && entities.contains dst do throwError "expected entity endpoints"
    unless m.targets.isEmpty || m.targets == [a,b] do throwError "incorrect endpoint names"
    let .ok [left,right] := (Json.parse m.note).bind (fromJson? (α := List Json))
      | throwError "missing bounds"
    let some predicate := d.value? | throwError "expected relationship definition"
    let used := predicate.getUsedConstants
    let fields := getStructureFields env src
    let order := fields.findIdx fun f => used.contains (src ++ f)
    return Json.mkObj [("source",src.toString),("target",dst.toString),
      ("perSource",left),("perTarget",right),("sourceOrder",toJson order)]
  let info ← getConstInfoInduct id
  unless info.type == mkSort .one do throwError "expected closed type"
  unless (entries.filter (fun x => x.decl == id)).length == 1 do throwError "duplicate annotation"
  if m.tag == ``value then return .null
  unless isStructure env id do throwError "expected structure"
  if m.tag == ``entity then
    unless (getStructureFields env id).contains m.note.toName do throwError "unknown identity"
  if m.tag == ``domain then
    let mut seen := []
    for (_,t) in (← signature (id ++ `mk)).1 do
      let_expr List elem := t | throwError "expected a list"
      let some name := elem.constName? | throwError "expected an entity"
      unless entities.contains name && !seen.contains name do throwError "invalid collection"
      seen := name :: seen
  return .null

def follows [DecidableEq S] (life : Lifecycle S) (old : Option S) (new : S) : Bool :=
  match old with
  | none => decide (new = life.initial)
  | some prior => decide (prior = new ∨ (prior,new) ∈ life.transitions)

private def limits (bound : Json) : MetaM (Option (String × String)) := do
  let .ok lo := bound.getObjValAs? Nat "min" | throwError "expected minimum"
  let .ok hi := bound.getObjValAs? (Option Nat) "max" | throwError "expected maximum"
  match hi with
  | none => return if lo == 0 then none else some (s!"at least {lo}",s!"{lo} ≤ count")
  | some n =>
    if n == lo then return some (s!"exactly {lo}",s!"count = {lo}")
    if lo == 0 then return some (s!"at most {n}",s!"count ≤ {n}")
    return some (s!"{lo} to {n}",s!"{lo} ≤ count ∧ count ≤ {n}")

elab "domain_laws% " observer:ident "[" ids:ident,* "]" : term => do
  let o ← resolveGlobalConstNoOverload observer
  let some snapshot := (← getConstInfo o).type.appArg!.constName? | throwError "expected snapshot"
  let entries := (marks.getState (← getEnv)).toList
  unless entries.any (fun m => m.decl == snapshot && m.tag == ``domain) do throwError "expected domain"
  let mut fields := []
  let mut checks := []
  let mut transitions := []
  for (field,t) in (← signature (snapshot ++ `mk)).1 do
    let_expr List elem := t | throwError "expected list"
    let some ty := elem.constName? | throwError "expected entity"
    let some mark := entries.find? (fun m => m.decl == ty && m.tag == ``entity) | throwError "expected entity"
    fields := (ty,(field,mark.note)) :: fields
    let title := s!"{ty.getString!}.{mark.note} is unique"
    checks := checks ++ [s!"Reglur.stateLaw {o} {reprStr title} (fun v => decide (v.{field}.map (·.{mark.note})).Nodup)"]
  for id in ids.getElems do
    let name ← resolveGlobalConstNoOverload id
    let some m := entries.find? (·.decl == name) | throwError "unknown domain declaration"
    let data ← domainFields entries m
    if m.tag == ``relationship then
      let [( _,a),(_,b)] := (← signature name).1 | throwError "expected endpoints"
      for (src,dst,key,params) in [(a,b,"perSource","x y"),(b,a,"perTarget","y x")] do
        let some (xs,_) := fields.lookup src.constName! | throwError "absent endpoint"
        let some (ys,_) := fields.lookup dst.constName! | throwError "absent endpoint"
        let some (phrase,test) ← limits (data.getObjValD key) | continue
        let title := s!"{name.getString!} requires {phrase} {dst.constName!.getString!} per {src.constName!.getString!}"
        let count := s!"(v.{ys}.filter fun y => decide ({name} {params})).length"
        checks := checks ++ [s!"Reglur.stateLaw {o} {reprStr title} (fun v => v.{xs}.all fun x => let count := {count}; decide ({test}))"]
    else if m.tag == ``lifecycle then
      let [f] := m.targets | throwError "missing field"
      let some (rows,key) := fields.lookup f.getPrefix | throwError "absent collection"
      let title := s!"{f.getPrefix.getString!}.{f.getString!} follows {name.getString!}"
      let previous := s!"(a.{rows}.filter fun x => decide (x.{key} = y.{key}))"
      let field := f.getString!
      transitions := transitions ++ [s!"Reglur.changeLaw {o} {reprStr title} (fun a b => b.{rows}.all fun y => let old := {previous}; if old.isEmpty then Reglur.Compiler.follows {name} none y.{field} else old.all fun x => Reglur.Compiler.follows {name} (some x.{field}) y.{field})"]
    else throwError "expected a relationship or lifecycle"
  let .ok term := Parser.runParserCategory (← getEnv) `term ("[" ++ String.intercalate "," (checks ++ transitions) ++ "]")
    | throwError "invalid check expression"
  Term.elabTerm term none

end Compiler
end Reglur
