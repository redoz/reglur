import Second

namespace Reglur

structure Lifecycle (State : Type) where
  initial : State
  terminal : List State
  transitions : List (State × State)

def Lifecycle.Allows (life : Lifecycle S) (a b : S) : Prop :=
  (a,b) ∈ life.transitions

instance [DecidableEq S] (life : Lifecycle S) (a b : S) : Decidable (life.Allows a b) := by
  unfold Lifecycle.Allows
  infer_instance

def Lifecycle.ValidHistory (life : Lifecycle S) (xs : List S) : Prop :=
  xs.head? = some life.initial ∧ ∀ pair ∈ xs.zip xs.tail, pair.1 = pair.2 ∨ life.Allows pair.1 pair.2

instance [DecidableEq S] (life : Lifecycle S) (xs : List S) : Decidable (life.ValidHistory xs) := by
  unfold Lifecycle.ValidHistory
  infer_instance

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
declare_syntax_cat limitSpec
syntax "." &"any" : limitSpec
syntax "." &"exactly" num : limitSpec
syntax "." &"atMost" num : limitSpec
syntax "." &"atLeast" num : limitSpec
syntax "." &"between" num num : limitSpec
syntax direction := "(" &"per" ident " := " limitSpec ")"
syntax (name := relationship) &"relationship" (("." &"manyToOne") <|> (direction direction)) : attr

private def bound (s : Syntax) : CoreM Json := do
  let numbers := s.getArgs.toList.filterMap Syntax.isNatLit?
  let (lo,hi) ← match s[1].getAtomVal, numbers with
    | "any", [] => pure (0,none)
    | "exactly", [n] => pure (n,some n)
    | "atLeast", [n] => pure (n,none)
    | "atMost", [n] => pure (0,some n)
    | "between", [a,b] => pure (a,some b)
    | _, _ => throwError "expected a cardinality"
  if hi.any (· < lo) then throwErrorAt s "the minimum number of matches exceeds the maximum"
  return Json.mkObj [("min",toJson lo),("max",toJson hi)]

private partial def listItems (e : Expr) : MetaM (List Expr) := do
  let e ← whnf e
  if e.isAppOf ``List.nil then return []
  let_expr List.cons _ a rest := e | throwError "expected a closed list"
  return a :: (← listItems rest)

private def graph (m : Mark) (entities : List Name) : MetaM Json := do
  let [field] := m.targets | throwError "missing lifecycle field"
  let entity := field.getPrefix
  unless entities.contains entity do throwError "`{field}` must be a field of an entity"
  unless (getStructureFields (← getEnv) entity).contains (.mkSimple field.getString!) do
    throwError "`{field}` is not a field of `{entity}`"
  let_expr Lifecycle state := (← getConstInfo m.decl).type | throwError "expected type `Reglur.Lifecycle`"
  let some type := state.constName? | throwError "expected type `Reglur.Lifecycle` of a named state"
  unless (← getConstInfo field).type.bindingBody! == mkConst type do
    throwError "`{field}` must have type `{type}` for this lifecycle"
  let .inductInfo info ← getConstInfo type | throwError "expected enumeration"
  let states := info.ctors
  for ctor in states do
    unless (← getConstInfoCtor ctor).numFields == 0 do throwError "expected enumeration"
  let_expr Lifecycle.mk _ start ends moves := (← whnf (mkConst m.decl)) | throwError "expected a state known at build time"
  let label := fun (e : Expr) => do
    let some n := (← whnf e).constName? | throwError "expected constant state"
    unless states.contains n do throwError "unknown state"
    pure n.getString!
  let initial ← label start
  let terminal ← (← listItems ends).mapM label
  let edges ← (← listItems moves).mapM fun e => do
    let_expr Prod.mk _ _ a b := (← whnf e) | throwError "expected edge"
    let edge := (← label a,← label b)
    if terminal.contains edge.1 then throwError "terminal state {edge.1} has a transition to {edge.2}"
    return edge
  let mut reached := [initial]
  for _ in states do
    for (a,b) in edges do
      if reached.contains a && !reached.contains b then reached := b :: reached
  for n in states.map Name.getString! do
    unless reached.contains n do throwError "unreachable state {n}"
    unless terminal.contains n || edges.any (·.1 == n) do throwError "{n} needs an outgoing transition"
  return Json.mkObj [("entity",entity.toString),("field",field.getString!),("stateType",type.toString),
    ("initial",initial),("terminal",toJson terminal),("edges",toJson edges)]

def domainFields (entries : List Mark) (m : Mark) : MetaM Json := do
  let env ← getEnv
  let entities := (entries.filter (·.tag == ``entity)).map (·.decl)
  let id := m.decl
  if m.tag == ``lifecycle then return ← graph m entities
  if m.tag == ``relationship then
    let d ← getConstInfo id
    let .forallE _ (.const src _) (.forallE _ (.const dst _) _ _) _ := d.type
      | throwError "expected a binary predicate"
    let .ok [left,right] := (Json.parse m.note).bind (fromJson? (α := List Json))
      | throwError "missing bounds"
    let used := d.getUsedConstantsAsSet
    let fields := getStructureFields env src
    let order := fields.findIdx fun f => used.contains (src ++ f)
    return Json.mkObj [("source",src.toString),("target",dst.toString),
      ("perSource",left),("perTarget",right),("sourceOrder",toJson order)]
  let .inductInfo info ← getConstInfo id | throwError "`{id}` must be a structure or inductive type"
  unless info.type == mkSort .one do throwError "`{id}` must be a type without parameters or indices"
  if m.tag == ``value then return .null
  if m.tag == ``entity then
    unless isStructure env id && (getStructureFields env id).contains m.targets.head! do
      throwError "`{id}` must be a structure with an identity field `{m.note}`"
  if m.tag == ``domain then
    unless isStructure env id do throwError "`@[domain]` needs a structure"
    let mut seen := []
    for field in getStructureFields env id do
      let projection := id ++ field
      let t := (← getConstInfo projection).type.bindingBody!
      let_expr List elem := t | throwError "`{projection}` must be a List of entities"
      let some name := elem.constName? | throwError "`{projection}` must be a List of entities"
      unless entities.contains name do throwError "`{name}` must be tagged `@[entity ...]`"
      if seen.contains name then throwError "`{id}` has more than one list of `{name}`"
      seen := name :: seen
  return .null

private def relationshipMark (entries : List Mark) (id : Name) (pair : Syntax) : CoreM Mark := do
  let .forallE a (.const src _) (.forallE b (.const dst _) (.sort .zero) .default) .default :=
      (← getConstInfo id).type | throwError "`{id}` must take two explicit entities and return Prop"
  for name in [src,dst] do
    unless entries.any (fun m => m.tag == ``entity && m.decl == name) do
      throwError "`{name}` must be tagged `@[entity ...]`"
  if pair[0].isAtom then
    return ⟨``relationship,id,"",[],"[{\"min\":1,\"max\":1},{\"min\":0,\"max\":null}]",false⟩
  unless a != b && pair[0][2].getId == a && pair[1][2].getId == b do
    throwError "name both arguments in order: {a}, {b}"
  let limits ← #[pair[0],pair[1]].mapM fun side => bound side[4]
  return ⟨``relationship,id,"",[a,b],(toJson limits).compress,false⟩

initialize
  for tag in [``entity,``value,``domain,``lifecycle,``relationship] do
    registerBuiltinAttribute {
      name := .mkSimple tag.getString!
      descr := "describe the domain"
      applicationTime := .afterCompilation
      add := fun decl stx scope => do
        let prior := (marks.getState (← getEnv)).toList
        let mark ← if tag == ``relationship then relationshipMark prior decl stx[1] else do
          let targets ← if tag == ``lifecycle then pure [← resolveGlobalConstNoOverload stx[1]]
            else if tag == ``entity then pure [stx[1].getId] else pure []
          let key := if tag == ``entity then stx[1].getId.getString! else ""
          let m : Mark := ⟨tag,decl,"",targets,key,false⟩
          discard <| (domainFields prior m).run'
          pure m
        unless scope == .global do throwError "domain annotations cannot be local or scoped"
        if prior.any (fun m => m.decl == decl && annotationRole m.tag == `domain) then
          throwError "conflicting domain annotations for `{decl}`"
        modifyEnv fun env => marks.addEntry env mark
    }

private def limits (bound : Json) : MetaM (Option (String × Domain.Bounds)) := do
  let .ok lo := bound.getObjValAs? Nat "min" | throwError "expected minimum"
  let .ok hi := bound.getObjValAs? (Option Nat) "max" | throwError "expected maximum"
  if lo == 0 && hi.isNone then return none
  let text := match hi with
    | none => s!"at least {lo}"
    | some n => if n == lo then s!"exactly {lo}" else if lo == 0 then s!"at most {n}" else s!"{lo} to {n}"
  return some (text,⟨lo,hi⟩)

private inductive Selection where
  | snapshot | step
deriving BEq

private def selected (entries : List Mark) (id : Ident) (mode : Option Selection) :
    Term.TermElabM Mark := do
  let name ← resolveGlobalConstNoOverload id
  let mark := entries.find? fun m => m.decl == name && annotationRole m.tag == `domain
  if let some m := mark then
    if m.tag == ``relationship && mode != some .step then return m
    if m.tag == ``lifecycle && mode != some .snapshot then return m
  match mode with
  | some .snapshot => throwErrorAt id "`{name}` must be tagged `@[relationship ...]`"
  | some .step => throwErrorAt id "`{name}` must be tagged `@[lifecycle ...]`"
  | none => throwErrorAt id "`{name}` must be a relationship or lifecycle"

structure Claim where
  title : String
  statement : Expr
  transition : Bool := false

private def claims (mode : Selection) (before after : Expr) (ids : Array Ident) :
    Term.TermElabM (List Claim) := do
  let type ← whnf (← inferType after)
  unless ← isDefEq type (← inferType before) do throwError "the snapshots must have the same type"
  let snapshot := type.constName?.getD .anonymous
  let entries := (marks.getState (← getEnv)).toList
  let some book := entries.find? (fun m => m.decl == snapshot && m.tag == ``domain)
    | throwError "expected a snapshot tagged `@[domain]`"
  let _ ← domainFields entries book
  let mut fields := []
  let mut checks : List Claim := []
  for field in getStructureFields (← getEnv) snapshot do
    let t := (← getConstInfo (snapshot ++ field)).type.bindingBody!
    let_expr List elem := t | throwError "expected list"
    let some ty := elem.constName? | throwError "expected entity"
    let some mark := entries.find? (fun m => m.decl == ty && m.tag == ``entity) | throwError "expected entity"
    let rows := mkConst (snapshot ++ field)
    let key := mkConst (.str ty mark.note)
    fields := (ty,(rows,key)) :: fields
    if mode != .step then
      let title := s!"{ty.getString!}.{mark.note} is unique"
      let keys ← mkAppM ``List.map #[key,mkApp rows after]
      checks := checks ++ [{ title, statement := ← mkAppM ``List.Nodup #[keys] }]
  for id in ids do
    let m ← selected entries id (some mode)
    let name := m.decl
    let collection := fun entity => do
      let some result := fields.lookup entity
        | throwErrorAt id "the domain has no collection of `{entity}`"
      pure result
    if mode == .snapshot then
      let data ← domainFields entries m
      let [( _,a),(_,b)] := (← signature name).1 | throwError "expected endpoints"
      for (src,dst,key) in [(a,b,"perSource"),(b,a,"perTarget")] do
        let (xs,_) ← collection src.constName!
        let (ys,_) ← collection dst.constName!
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
    else
      let [f] := m.targets | throwError "missing field"
      let (rows,key) ← collection f.getPrefix
      let title := s!"{f.getPrefix.getString!}.{f.getString!} follows {name.getString!}"
      let result ← mkAppM ``Domain.follows #[mkConst name,key,mkConst f,mkApp rows before,mkApp rows after]
      checks := checks ++ [⟨title,← mkEq result (toExpr true),true⟩]
  return checks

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
  let_expr Observer _ view := (← whnf (← inferType o))
    | throwErrorAt observer "expected a Reglur.Observer of a domain snapshot"
  let entries := (marks.getState (← getEnv)).toList
  let classified ← ids.getElems.mapM fun id => do
    return (id, (← selected entries id none).tag)
  withLocalDeclD `a view fun a => withLocalDeclD `b view fun b => do
    let mut laws := #[]
    for (mode,tag) in [(Selection.snapshot,``relationship),(.step,``lifecycle)] do
      let group := (classified.filter (·.2 == tag)).map Prod.fst
      for c in ← claims mode a b group do
        let check ← mkLambdaFVars (if c.transition then #[a,b] else #[b]) (← mkDecide c.statement)
        laws := laws.push (← mkAppM (if c.transition then ``changeLaw else ``stateLaw) #[o,toExpr c.title,check])
    mkListLit (mkConst ``Law) laws.toList

end Compiler
end Reglur
