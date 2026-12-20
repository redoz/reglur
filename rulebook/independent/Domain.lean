import Second

namespace Reglur

structure Lifecycle (State : Type) where
  initial : State
  terminal : List State
  transitions : List (State × State)

def Lifecycle.Allows (life : Lifecycle S) (a b : S) : Prop :=
  a = b ∨ (a,b) ∈ life.transitions

def Lifecycle.ValidHistory (life : Lifecycle S) (xs : List S) : Prop :=
  xs.head? = some life.initial ∧ ∀ pair ∈ xs.zip xs.tail, life.Allows pair.1 pair.2

structure Effect (View Returned : Type) where
  returned : Returned
  after : View

namespace Domain

structure Bounds where
  lower : Nat
  upper : Option Nat

def Bounds.accepts (b : Bounds) (n : Nat) : Bool :=
  decide (b.lower ≤ n) && b.upper.all (n ≤ ·)

private def within (b : Bounds) (r : A → B → Prop) [∀ x y, Decidable (r x y)]
    (xs : List A) (ys : List B) : Prop :=
  ∀ x ∈ xs, let n := (ys.filter fun y => decide (r x y)).length
            b.lower ≤ n ∧ n ≤ b.upper.getD n

open scoped Classical in
def CountsWithin (b : Bounds) (r : A → B → Prop) (xs : List A) (ys : List B) : Prop :=
  within b r xs ys

instance (b : Bounds) (r : A → B → Prop) [d : ∀ x y, Decidable (r x y)]
    (xs : List A) (ys : List B) : Decidable (CountsWithin b r xs ys) := by
  haveI : Decidable (within b r xs ys) := by unfold within; infer_instance
  apply decidable_of_iff (within b r xs ys)
  unfold CountsWithin
  rw [Subsingleton.elim (fun x y => Classical.propDecidable (r x y)) d]

abbrev ManyToOne (r : A → B → Prop) (xs : List A) (ys : List B) :=
  CountsWithin ⟨1,some 1⟩ r xs ys

def follows [DecidableEq K] [DecidableEq S] (life : Lifecycle S) (key : A → K)
    (state : A → S) (before after : List A) : Bool :=
  after.all fun y =>
    let previous := before.filter fun x => decide (key x = key y)
    if previous.isEmpty then decide (state y = life.initial)
    else previous.all fun x =>
      decide (state x = state y ∨ (state x,state y) ∈ life.transitions)

end Domain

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
        if (marks.getState (← getEnv)).any (fun m => m.decl == decl && annotationRole m.tag == `domain) then
          throwError "conflicting domain annotations for `{decl}`"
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
        modifyEnv fun env => marks.addEntry env ⟨tag,decl,"",targets,note,false⟩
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

private def limits (bound : Json) : MetaM (Option (String × Domain.Bounds)) := do
  let .ok lo := bound.getObjValAs? Nat "min" | throwError "expected minimum"
  let .ok hi := bound.getObjValAs? (Option Nat) "max" | throwError "expected maximum"
  if lo == 0 && hi.isNone then return none
  let text := match hi with
    | none => s!"at least {lo}"
    | some n => if n == lo then s!"exactly {lo}" else if lo == 0 then s!"at most {n}" else s!"{lo} to {n}"
  return some (text,⟨lo,hi⟩)

inductive Selection where
  | snapshot | step | laws
deriving BEq

structure Claim where
  title : String
  statement : Expr
  transition : Bool := false

private def claims (mode : Selection) (before after : Expr) (ids : Array Ident) :
    Term.TermElabM (List Claim) := do
  let type ← whnf (← inferType after)
  unless ← isDefEq type (← inferType before) do throwError "different snapshot types"
  let some snapshot := type.constName? | throwError "expected snapshot"
  let entries := (marks.getState (← getEnv)).toList
  let some book := entries.find? (fun m => m.decl == snapshot && m.tag == ``domain)
    | throwError "expected domain"
  let _ ← domainFields entries book
  let mut fields := []
  let mut checks : List Claim := []
  let mut transitions : List Claim := []
  for (field,t) in (← signature (snapshot ++ `mk)).1 do
    let_expr List elem := t | throwError "expected list"
    let some ty := elem.constName? | throwError "expected entity"
    let some mark := entries.find? (fun m => m.decl == ty && m.tag == ``entity) | throwError "expected entity"
    let rows := mkConst (snapshot ++ field.toName)
    let key := mkConst (ty ++ mark.note.toName)
    fields := (ty,(rows,key)) :: fields
    if mode != .step then
      let title := s!"{ty.getString!}.{mark.note} is unique"
      let keys ← mkAppM ``List.map #[key,mkApp rows after]
      checks := checks ++ [{ title, statement := ← mkAppM ``List.Nodup #[keys] }]
  for id in ids do
    let name ← resolveGlobalConstNoOverload id
    let some m := entries.find? (·.decl == name) | throwError "unknown domain declaration"
    let data ← domainFields entries m
    if m.tag == ``relationship && mode != .step then
      let [( _,a),(_,b)] := (← signature name).1 | throwError "expected endpoints"
      for (src,dst,key) in [(a,b,"perSource"),(b,a,"perTarget")] do
        let some (xs,_) := fields.lookup src.constName! | throwError "absent endpoint"
        let some (ys,_) := fields.lookup dst.constName! | throwError "absent endpoint"
        let some (phrase,bounds) ← limits (data.getObjValD key) | continue
        let title := s!"{name.getString!} requires {phrase} {dst.constName!.getString!} per {src.constName!.getString!}"
        let rel := if key == "perSource" then mkConst name else
          mkLambda `b .default b (mkLambda `a .default a (mkApp2 (mkConst name) (mkBVar 0) (mkBVar 1)))
        let args := #[rel,mkApp xs after,mkApp ys after]
        let statement ← if bounds.lower == 1 && bounds.upper == some 1 then
            mkAppM ``Domain.ManyToOne args
          else
            let range := mkApp2 (mkConst ``Domain.Bounds.mk) (toExpr bounds.lower) (toExpr bounds.upper)
            mkAppM ``Domain.CountsWithin (#[range] ++ args)
        checks := checks ++ [⟨title,statement,false⟩]
    else if m.tag == ``lifecycle && mode != .snapshot then
      let [f] := m.targets | throwError "missing field"
      let some (rows,key) := fields.lookup f.getPrefix | throwError "absent collection"
      let title := s!"{f.getPrefix.getString!}.{f.getString!} follows {name.getString!}"
      let result ← mkAppM ``Domain.follows #[mkConst name,key,mkConst f,mkApp rows before,mkApp rows after]
      transitions := transitions ++ [⟨title,← mkEq result (toExpr true),true⟩]
    else throwErrorAt id "invalid selection for this domain check"
  return checks ++ transitions

private def conjunction (xs : List Claim) : Expr :=
  match xs with
  | [] => mkConst ``True
  | x :: rest => rest.foldl (fun p y => mkApp2 (mkConst ``And) p y.statement) x.statement

elab "domain_valid% " v:term:max " [" ids:ident,* "]" : term => do
  let view ← Term.elabTermAndSynthesize v none
  Term.tryPostponeIfMVar (← whnf (← inferType view))
  return conjunction (← claims .snapshot view view ids.getElems)

elab "domain_step% " a:term:max b:term:max " [" ids:ident,* "]" : term => do
  let before ← Term.elabTermAndSynthesize a none
  let type ← inferType before
  Term.tryPostponeIfMVar (← whnf type)
  let after ← Term.elabTermAndSynthesize b (some type)
  return conjunction (← claims .step before after ids.getElems)

elab "domain_laws% " observer:term:max " [" ids:ident,* "]" : term => do
  let o ← Term.elabTermAndSynthesize observer none
  let_expr Observer _ view := (← whnf (← inferType o)) | throwError "expected observer"
  withLocalDeclD `a view fun a => withLocalDeclD `b view fun b => do
    let laws ← (← claims .laws a b ids.getElems).mapM fun c => do
      let check ← mkLambdaFVars (if c.transition then #[a,b] else #[b]) (← mkDecide c.statement)
      mkAppM (if c.transition then ``changeLaw else ``stateLaw) #[o,toExpr c.title,check]
    mkListLit (mkConst ``Law) laws

end Compiler
end Reglur
