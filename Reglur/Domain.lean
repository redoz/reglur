import Lean
import Reglur.Cardinality
import Reglur.Annotations

/-!
# The domain of a rulebook

An entity has a key. Two records with the same key describe the same entity
but need not be equal. A domain lists the entities present at one instant.
`domain_valid% bank [ownership]` asks whether the keys in that snapshot are
unique and the named relationships hold.
-/

namespace Reglur.Domain

open Lean Elab Term Meta

structure Collection where
  field : Name
  entity : Name
  key : Name
deriving Inhabited

inductive Declaration where
  | value
  | entity (key : Name)
  | relationship (source target : Name) (perSource perTarget : Bounds)
  | lifecycle (field : Name)
  | domain (collections : Array Collection)
deriving Inhabited

initialize registry : SimplePersistentEnvExtension (Name × Declaration) (NameMap Declaration) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun entries (name, decl) => entries.insert name decl
    addImportedFn := fun imports =>
      imports.foldl
        (fun entries group => group.foldl (fun acc (name, decl) => acc.insert name decl) entries)
        {}
  }

def lookup (env : Environment) (name : Name) : Option Declaration :=
  (registry.getState env).find? name

def record (name : Name) (kind : AttributeKind) (decl : Declaration) : CoreM Unit := do
  unless kind == .global do
    throwError "domain annotations cannot be local or scoped"
  if (lookup (← getEnv) name).isSome then
    throwError "`{name}` already has a domain annotation"
  assignAnnotation `domain name
  modifyEnv (registry.addEntry · (name, decl))

private def checkType (name : Name) : CoreM Unit := do
  let .inductInfo info ← getConstInfo name
    | throwError "`{name}` must be a structure or inductive type"
  unless info.type == mkSort .one do
    throwError "`{name}` must be a type without parameters or indices"

syntax (name := value) &"value" : attr
syntax (name := entity) &"entity" ident : attr
declare_syntax_cat cardinality
syntax "." &"exactly" num : cardinality
syntax "." &"atLeast" num : cardinality
syntax "." &"atMost" num : cardinality
syntax "." &"between" num num : cardinality
syntax "." &"any" : cardinality
declare_syntax_cat relationshipSpec
syntax "." &"manyToOne" : relationshipSpec
syntax "(" &"per" ident " := " cardinality ")" "(" &"per" ident " := " cardinality ")"
  : relationshipSpec
syntax (name := relationship) &"relationship" relationshipSpec : attr
syntax (name := domain) &"domain" : attr

def Bounds.wellFormed (bounds : Bounds) : Bool := bounds.upper.all (bounds.lower ≤ ·)

def hasIdentityField {α : Type} [BEq α] (fields : Array α) (key : α) : Bool := fields.contains key

private def readBounds (stx : TSyntax `cardinality) : CoreM Bounds := do
  match stx with
  | `(cardinality| .exactly $n:num) => return ⟨n.getNat, some n.getNat⟩
  | `(cardinality| .atLeast $n:num) => return ⟨n.getNat, none⟩
  | `(cardinality| .atMost $n:num) => return ⟨0, some n.getNat⟩
  | `(cardinality| .any) => return ⟨0, none⟩
  | `(cardinality| .between $lo:num $hi:num) =>
    let bounds : Bounds := ⟨lo.getNat, some hi.getNat⟩
    unless bounds.wellFormed do
      throwErrorAt stx "the minimum number of matches cannot exceed the maximum"
    return bounds
  | _ => throwErrorAt stx "expected a cardinality"

initialize
  registerBuiltinAttribute {
    name := `value
    descr := "a domain value compared by ordinary Lean equality"
    applicationTime := .afterCompilation
    add := fun name _ kind => do
      checkType name
      record name kind .value
  }

initialize
  registerBuiltinAttribute {
    name := `entity
    descr := "an entity identified by one field of a structure"
    applicationTime := .afterCompilation
    add := fun name stx kind => do
      checkType name
      let `(attr| entity $key:ident) := stx
        | throwError "expected an identity field"
      let env ← getEnv
      unless isStructure env name && hasIdentityField (getStructureFields env name) key.getId do
        throwError "`{name}` must be a structure with an identity field `{key.getId}`"
      record name kind (.entity (name ++ key.getId))
  }

-- Keep the named proposition in proofs and use its body only to find a decision procedure.
private def inferRelationshipDecision (info : ConstantInfo) : MetaM Unit := do
  if !info.isDefinition || (← isReducible info.name) then return
  forallTelescope info.type fun args _ => do
    let relation := mkAppN (← mkConstWithLevelParams info.name) args
    let target := mkApp (mkConst ``Decidable) relation
    if let some supplied ← synthInstance? target then
      unless supplied.isAppOf ``Classical.propDecidable do
        return
    let some body ← unfoldDefinition? relation
      | return
    let some decision ← synthInstance? (mkApp (mkConst ``Decidable) body)
      | return
    let name ← mkAuxDeclName `_decidable
    -- A classical decision or a comparison involving an axiom may be proof-only.
    discard <| mkAuxDefinition name (← mkForallFVars args target) (← mkLambdaFVars args decision)
      (logCompileErrors := false)
    unless isNoncomputable (← getEnv) name do
      registerInstance name .global (eval_prio low)

initialize
  registerBuiltinAttribute {
    name := `relationship
    descr := "how many matches each entity must have on each side"
    applicationTime := .afterCompilation
    add := fun name stx kind => do
      let info ← getConstInfo name
      let .forallE x (.const source _) (.forallE y (.const target _) (.sort .zero) .default)
            .default :=
          info.type
        | throwError "`{name}` must take two explicit entities and return Prop"
      for endpoint in [source, target] do
        let some (.entity _) := lookup (← getEnv) endpoint
          | throwError "`{endpoint}` must be tagged `@[entity ...]`"
      let `(attr| relationship $spec:relationshipSpec) := stx
        | throwError "expected relationship bounds"
      let (left, right) ←
        match spec with
        | `(relationshipSpec| (per $a:ident := $l:cardinality) (per $b:ident := $r:cardinality)) =>
          do
            unless x != y && a.getId == x && b.getId == y do
              throwErrorAt stx "name both arguments in order: `(per {x} := ...) (per {y} := ...)`"
            pure (← readBounds l, ← readBounds r)
        | `(relationshipSpec| .manyToOne) => pure (Bounds.mk 1 (some 1), Bounds.mk 0 none)
        | _ => throwErrorAt stx "expected relationship bounds"
      record name kind (.relationship source target left right)
      (inferRelationshipDecision info).run'
  }

initialize
  registerBuiltinAttribute {
    name := `domain
    descr := "a snapshot with one list per entity type"
    applicationTime := .afterCompilation
    add := fun name _ kind => do
      checkType name
      let env ← getEnv
      unless isStructure env name do
        throwError "`@[domain]` needs a structure"
      let mut collections : Array Collection := #[]
      for field in getStructureFields env name do
        let projection := name ++ field
        let .forallE _ _ (.app (.const ``List _) (.const entity _)) _ :=
            (← getConstInfo projection).type
          | throwError "`{projection}` must be a List of entities"
        let some (.entity key) := lookup env entity
          | throwError "`{entity}` must be tagged `@[entity ...]`"
        if collections.any (·.entity == entity) then
          throwError "`{name}` has more than one list of `{entity}`"
        collections := collections.push ⟨projection, entity, key⟩
      record name kind (.domain collections)
  }

/-- Exactly one matching entry per source, independently of key uniqueness. -/
def ManyToOne {α β : Type} (rel : α → β → Prop) (sources : List α) (targets : List β) : Prop :=
  CountsWithin ⟨1, some 1⟩ rel sources targets

instance
    {α β : Type} (rel : α → β → Prop) [∀ x y, Decidable (rel x y)]
    (sources : List α) (targets : List β)
    : Decidable (ManyToOne rel sources targets) := by
  unfold ManyToOne
  infer_instance

private def checkSide (bounds : Bounds) (rel sources targets : Expr) : MetaM (Option Expr) := do
  if bounds == ⟨0, none⟩ then return none
  if bounds == ⟨1, some 1⟩ then
    return some (← mkAppM ``ManyToOne #[rel, sources, targets])
  let limits ← mkAppM ``Bounds.mk #[toExpr bounds.lower, toExpr bounds.upper]
  return some (← mkAppM ``CountsWithin #[limits, rel, sources, targets])

def Bounds.description (bounds : Bounds) : String :=
  match bounds.upper with
  | none => s!"at least {bounds.lower}"
  | some hi =>
    if hi == bounds.lower then
      s!"exactly {hi}"
    else if bounds.lower == 0 then
      s!"at most {hi}"
    else
      s!"{bounds.lower} to {hi}"

structure Claim where
  declaration : Name
  title : String
  proposition : Expr
  perSource : Option Bool := none

/-- Snapshot proofs and executable laws use the same claims. -/
def snapshotClaims (bank : Expr) (relations : Array Ident) : TermElabM (Array Claim) := do
  let type ← whnf (← inferType bank)
  let env ← getEnv
  let some (.domain collections) := lookup env (type.getAppFn.constName?.getD .anonymous)
    | throwError "expected a snapshot tagged `@[domain]`"
  let rows : Name → TermElabM Expr := fun entity => do
    let some collection := collections.find? (·.entity == entity)
      | throwError "the domain has no collection of `{entity}`"
    pure (mkApp (mkConst collection.field) bank)
  let mut claims : Array Claim := #[]
  for collection in collections do
    let keys ← mkAppM ``List.map #[mkConst collection.key, ← rows collection.entity]
    let title := s!"{collection.entity.getString!}.{collection.key.getString!} is unique"
    claims :=
      claims.push {
        declaration := collection.key
        title
        proposition := ← mkAppM ``List.Nodup #[keys]
      }
  for id in relations do
    let name ← resolveGlobalConstNoOverload id
    let some (.relationship source target left right) := lookup env name
      | throwErrorAt id "`{name}` must be tagged `@[relationship ...]`"
    let sources ← withRef id (rows source)
    let targets ← withRef id (rows target)
    let rel := Lean.mkConst name
    let title (bounds : Bounds) (fromType toType : Name) :=
      s!"{name.getString!} requires {bounds.description} {toType.getString!} per \
        {fromType.getString!}"
    if let some claim ← checkSide left rel sources targets then
      claims := claims.push ⟨name, title left source target, claim, some true⟩
    let reverse ← whnf (← mkAppM ``flip #[rel])
    if let some claim ← checkSide right reverse targets sources then
      claims := claims.push ⟨name, title right target source, claim, some false⟩
  return claims

def conjunction (claims : Array Claim) : Expr := Id.run do
  let claims := claims.map (·.proposition)
  let first :: rest := claims.toList
    | return Lean.mkConst ``True
  return rest.foldl mkAnd first

/--
Relationships are selected here so that importing another chapter cannot
silently change the meaning of an existing claim.
-/
elab "domain_valid% " snapshot:term:max " [" relations:ident,* "]" : term => do
  let bank ← elabTermAndSynthesize snapshot none
  tryPostponeIfMVar (← whnf (← inferType bank))
  return conjunction (← snapshotClaims bank relations.getElems)

end Reglur.Domain
