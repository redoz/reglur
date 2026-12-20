import ReglurSpec.Lifecycles
import Fixtures.Fleet
import Fixtures.Roster

namespace ReglurSpec.Validation.Snapshots
open Reglur

chapter "Laws derived from a domain" where
  description := "Use @[value] on a structure or inductive type compared by Lean equality. Use @[entity key] on a structure identified by one of its fields. A @[domain] snapshot is a structure with one List per included entity type. These types have no parameters or indices. Reject other fields and repeated entity types."

inductive Bound where
  | exactly (n : Nat)
  | atLeast (n : Nat)
  | atMost (n : Nat)
  | between (lo hi : Nat)
  | any

/-- In @[relationship (per order := .exactly 1) (per customer := .any)] the arguments must be named order and customer, in that order. This example is equivalent to @[relationship .manyToOne]. The source and target can have the same type. -/
@[rule "Interpret each directional bound independently. Reject a range whose upper limit is smaller than its lower limit."]
def bounds (written : Bound) (accepted : Option Cardinality) : Prop :=
  accepted = match written with
    | .exactly n => some ⟨n,some n⟩
    | .atLeast n => some ⟨n,none⟩
    | .atMost n => some ⟨0,some n⟩
    | .between lo hi => if lo ≤ hi then some ⟨lo,some hi⟩ else none
    | .any => some ⟨0,none⟩

inductive AnnotationIssue where
  | grammar | inductiveType | closedType | identity | structureExpected
  | listField | entityExpected | repeatedCollection
  | signature | argumentNames | sourceRange | targetRange
  | unknownField | owner | projection | lifecycleType | stateType | enumeration
  | unknownState | terminalEdge | unreachable | missingExit | scope | duplicate
deriving DecidableEq

inductive AttributeToken where
  | word (text : String) | identifier | numeral
deriving DecidableEq

open AttributeToken in
def directionalSyntax : List AttributeToken → Bool
  | [word "any"] => true
  | [word kind, numeral] => ["atLeast", "atMost", "exactly"].contains kind
  | [word "between", numeral, numeral] => true
  | _ => false

open AttributeToken in
def domainSyntax : List AttributeToken → Bool
  | [word kind] => ["value", "domain"].contains kind
  | [word kind, identifier] => ["entity", "lifecycle"].contains kind
  | [word "relationship", word ".", word "manyToOne"] => true
  | word "relationship" :: word "(" :: word "per" :: identifier :: word ":=" :: word "." :: rest =>
    let first := rest.takeWhile (· != word ")")
    match rest.drop first.length with
    | word ")" :: word "(" :: word "per" :: identifier :: word ":=" :: word "." :: last =>
      directionalSyntax first && last.getLast? == some (word ")") && directionalSyntax last.dropLast
    | _ => false
  | _ => false

/-- Read the tokens of one attribute after any scope modifier. Use word for fixed keywords and punctuation, identifier for a Lean ident (including a qualified or quoted name), and numeral for a Lean num. Omit whitespace, comments and the enclosing attribute brackets. Parsing precedes declaration checks. -/
@[rule "A domain annotation must supply exactly the arguments of its written form."]
def annotationSyntax (tokens : List AttributeToken) (accepted : Bool) : Prop :=
  accepted = domainSyntax tokens

inductive IssueLocation where
  | token | attribute | field | firstBound | secondBound
deriving DecidableEq

@[rule "Point at the unexpected token, unresolved field or reversed bound when possible. Otherwise point at the annotation name."]
def annotationLocation (issue : AnnotationIssue) (location : IssueLocation) : Prop :=
  location = match issue with
    | .grammar => .token
    | .unknownField => .field
    | .sourceRange => .firstBound
    | .targetRange => .secondBound
    | _ => .attribute

inductive FieldShape where
  | other | unregistered | collection (entity : String)

inductive TypeRole where
  | value | entity (directKey : Bool) | snapshot (fields : List FieldShape)

def collectionIssue (seen : List String) : List FieldShape → Option AnnotationIssue
  | [] => none
  | .other :: _ => some .listField
  | .unregistered :: _ => some .entityExpected
  | .collection name :: rest =>
    if seen.contains name then some .repeatedCollection else collectionIssue (name :: seen) rest

def typeIssue (inductiveDecl closed record : Bool) (role : TypeRole) : Option AnnotationIssue :=
  if !inductiveDecl then some .inductiveType
  else if !closed then some .closedType
  else match role with
    | .value => none
    | .entity key => if record && key then none else some .identity
    | .snapshot fields => if record then collectionIssue [] fields else some .structureExpected

structure TypeDeclaration where
  inductiveDecl : Bool
  closed : Bool
  record : Bool
  role : TypeRole

@[rule "Check the declared type before the identity field or snapshot collections. Finish each collection in field order."]
def domainType (input : TypeDeclaration) (issue : Option AnnotationIssue) : Prop :=
  issue = typeIssue input.inductiveDecl input.closed input.record input.role

open Lean in
run_meta do
  addDocStringCore ``domainType ("Write @[value], @[entity key] or @[domain]. The declaration itself must be inductive (including a structure), of type Type, without parameters or indices. Do not unfold aliases. A value need not be a record. An entity needs a structure and one identifier naming a direct field, not a computed property or an inherited projection. The key's own type is unrestricted here.\n\n" ++
    "For a snapshot require a structure. An empty snapshot is valid. For each direct field require List E with a named constant E, then its existing entity annotation, then no earlier collection of E. Inspect the elaborated projection result without unfolding aliases. Field defaults do not change this test.\n\n" ++
    "Aviary: the two directional limits require one nest per bird and allow up to four birds per nest.\n\n```lean\n" ++
    (include_str "../cleanroom/declarations/Aviary.lean").trimAscii.toString ++ "\n```")

inductive Directions where
  | manyToOne
  | named (namesInOrder : Bool) (source target : Bound)

structure RelationshipShape where
  binary : Bool
  sourceEntity : Bool
  targetEntity : Bool
  limits : Directions

def reversedRange : Bound → Bool
  | .between lo hi => lo > hi
  | _ => false

def relationshipIssue (binary sourceEntity targetEntity : Bool) (limits : Directions) : Option AnnotationIssue :=
  if !binary then some .signature
  else if !sourceEntity || !targetEntity then some .entityExpected
  else match limits with
    | .manyToOne => none
    | .named ordered a b =>
      if !ordered then some .argumentNames
      else if reversedRange a then some .sourceRange
      else if reversedRange b then some .targetRange
      else none

/-- Write @[relationship .manyToOne] or @[relationship (per x := bound) (per y := bound)]. There are no other shorthands. A bound is .any, .exactly n, .atLeast n, .atMost n or .between lo hi with Lean natural numeral tokens, not expressions. Require exactly two explicit binders of named constant types returning Prop. Check the source entity before the target, without unfolding aliases. No body or decision procedure is required here. The shorthand permits anonymous arguments. For named directions require distinct binder names and the two matching identifiers in order. Point at the dot of the first reversed range. -/
@[rule "Check the relationship signature and endpoints before the argument names, then the source limit before the target limit."]
def relationshipDeclaration (input : RelationshipShape) (issue : Option AnnotationIssue) : Prop :=
  issue = relationshipIssue input.binary input.sourceEntity input.targetEntity input.limits

structure Annotation where
  contents : Option AnnotationIssue
  globalScope : Bool
  occupied : Bool

/-- Check annotations at declaration, including those added later by attribute, before any use or rulebook assembly. Lean syntax errors point to the unexpected token. Resolve a lifecycle field at its identifier. Except for these and reversed ranges, report the first cause at the attribute name. Check each attribute in written order. Only global annotations are allowed. The five domain annotations compete for one role. -/
@[rule "Check the annotation's contents before its scope and check scope before a competing domain annotation."]
def annotationResult (input : Annotation) (issue : Option AnnotationIssue) : Prop :=
  issue = (input.contents.orElse fun _ =>
    if !input.globalScope then some .scope else if input.occupied then some .duplicate else none)

structure StateStatus where
  reachable : Bool
  terminal : Bool
  outgoing : Bool

def stateIssue : List StateStatus → Option AnnotationIssue
  | [] => none
  | s :: rest =>
    if !s.reachable then some .unreachable
    else if !s.terminal && !s.outgoing then some .missingExit
    else stateIssue rest

inductive EdgeStatus where
  | unreadable | leavesTerminal | allowed

def graphIssue (states : List StateStatus) : List EdgeStatus → Option AnnotationIssue
  | [] => stateIssue states
  | .unreadable :: _ => some .unknownState
  | .leavesTerminal :: _ => some .terminalEdge
  | .allowed :: rest => graphIssue states rest

structure LifecycleShape where
  resolved : Bool
  entityOwner : Bool
  directField : Bool
  lifecycle : Bool
  sameState : Bool
  enumeration : Bool
  knownStartAndLists : Bool
  edges : List EdgeStatus
  states : List StateStatus

def lifecycleIssue (shape : LifecycleShape) : Option AnnotationIssue :=
  if !shape.resolved then some .unknownField
  else if !shape.entityOwner then some .owner
  else if !shape.directField then some .projection
  else if !shape.lifecycle then some .lifecycleType
  else if !shape.sameState then some .stateType
  else if !shape.enumeration then some .enumeration
  else if !shape.knownStartAndLists then some .unknownState
  else graphIssue shape.states shape.edges

/-- Write @[lifecycle Entity.field] with one Lean identifier. Resolve it without overloading. Its owner must be an entity and the field a direct projection. Require the exact type Reglur.Lifecycle S for a named S and the field's declared result S, without unfolding type aliases. S must be an inductive enumeration of nullary constructors; @[value] is optional. Reduce the initial state, terminal list and its elements, then the transition list at build time. For each edge read both constructors before checking its source. Preserve repeated terminals and edges. In constructor order check reachability before the need for an exit for that state. Cycles are allowed. -/
@[rule "Check the lifecycle field before the graph. Reject transitions from terminal states before checking each state's reachability and exits."]
def lifecycleDeclaration (shape : LifecycleShape) (issue : Option AnnotationIssue) : Prop :=
  issue = lifecycleIssue shape

inductive DomainUse where
  | valid | step | laws
deriving DecidableEq

inductive SelectedName where
  | unknown | ambiguous | other
  | relation (source target : String) (constrained decidable : Bool)
  | life (entity : String) (equality : Bool)

structure DomainRequest where
  use : DomainUse
  observer : Bool
  sameType : Bool
  collections : Option (List (String × Bool))
  selected : List SelectedName
  decoder : Bool

inductive SelectionIssue where
  | observer | differentTypes | snapshot
  | unknown (position : Nat) | ambiguous (position : Nat) | role (position : Nat)
  | collection (position : Nat) (entity : String)
  | equality | decision | decoder
deriving DecidableEq

inductive SelectionSite where
  | expression | observer | item (position : Nat)
deriving DecidableEq

/-- Count from one in the original list, including repetitions, even when the law generator groups the selections by role. An expression error points at the opening macro name. Syntax errors such as a trailing comma are ordinary Lean parser errors at the unexpected token. -/
@[rule "Point at the selected identifier for a bad name, role or missing collection. Point at the observer for a non-observer argument."]
def selectionLocation (issue : SelectionIssue) (site : SelectionSite) : Prop :=
  site = match issue with
    | .unknown n | .ambiguous n | .role n | .collection n _ => .item n
    | .observer => .observer
    | _ => .expression

def nameIssue (mode : DomainUse) (entry : SelectedName × Nat) : Option SelectionIssue :=
  let position := entry.2 + 1
  match entry.1 with
  | .unknown => some (.unknown position)
  | .ambiguous => some (.ambiguous position)
  | .other => some (.role position)
  | .relation .. => if mode = .step then some (.role position) else none
  | .life .. => if mode = .valid then some (.role position) else none

def requiredRows (included : List String) (entry : SelectedName × Nat) : Option SelectionIssue :=
  let position := entry.2 + 1
  match entry.1 with
  | .relation a b .. =>
    ([a,b].find? (!included.contains ·)).map (.collection position ·)
  | .life entity equality =>
    if !included.contains entity then some (.collection position entity)
    else if !equality then some .equality else none
  | _ => none

def selectionIssue (request : DomainRequest) : Option SelectionIssue := Id.run do
  let entries := request.selected.zipIdx
  if request.use = .step && !request.sameType then return some .differentTypes
  if request.use = .laws then
    if !request.observer then return some .observer
    if let some error := entries.findSome? (nameIssue .laws) then return some error
  let some collections := request.collections | return some .snapshot
  let rows := collections.map Prod.fst
  if request.use ≠ .laws then
    return entries.findSome? fun entry =>
      (nameIssue request.use entry).orElse fun _ => requiredRows rows entry
  let (relations,lives) := entries.partition fun e => match e.1 with
    | .relation .. => true
    | _ => false
  if let some error := relations.findSome? (requiredRows rows) then return some error
  for (_,decidable) in collections do
    if !decidable then return some .decision
    if !request.decoder then return some .decoder
  if relations.any (fun e => match e.1 with
      | .relation _ _ true false => true
      | _ => false) then return some .decision
  return lives.findSome? (requiredRows rows)

@[rule "Check each proposition selection in order. For outside laws check all names first, then snapshot obligations, then lifecycles."]
def firstSelectionIssue (request : DomainRequest) (issue : Option SelectionIssue) : Prop :=
  issue = selectionIssue request

run_meta do
  Lean.addDocStringCore ``firstSelectionIssue ("Write domain_valid% snapshot [relationships], domain_step% before after [lifecycles] or domain_laws% observer [relationships and lifecycles]. Each argument is one Lean term at maximum precedence. Parenthesise a compound term. Use a comma-separated list of identifiers, possibly empty, without a trailing comma. Keep repetitions. Lean reports syntax and argument elaboration errors at their source before selection checks.\n\n" ++
    "For a step use the first type as the expected type of the second, then require definitionally equal types. Reduce the snapshot type to weak head normal form. No collections value means the type lacks @[domain]; an empty list means a valid empty domain. For a proposition check the domain before any name. Resolve each global identifier without overloading, then check its role and required collections before moving on. Require source before target even for .any in both directions. A lifecycle needs its entity collection and decidable key and state equality.\n\n" ++
    "For laws require an expression of type Reglur.Observer M V, registered or not. Resolve and classify every selection from left to right before checking V. Check all relationship collections in selection order before building any executable check. For each key in field order and then each constrained direction require Decidable of its obligation, then Lean.FromJson V. Each collection pairs the entity name with whether key uniqueness is decidable. An empty domain with no obligations needs neither. Only then check lifecycle collections and equality. A predicate without a decision procedure can still appear in a proposition or an unconstrained relationship.\n\n" ++
    "A local binder does not hide a global selection. If two open namespaces supply a name, qualify it even when only one declaration has the required role. In Greenhouse, domain_valid% m [near, missing] with m : MapOnly fails at near for lack of Bed. For an observer of MapOnly, domain_laws% observer [near, missing] fails at missing first.\n\n```lean\n" ++
    (include_str "../cleanroom/declarations/Greenhouse.lean").trimAscii.toString ++ "\n```")

structure Collection where
  Entity : Type
  Key : Type
  key : Entity → Key
  entries : List Entity

/-- domain_valid% snapshot [relationships] always checks every collection. It checks only the relationships in the list. Both ends of each selected relationship must occur in the snapshot type, even for unrestricted bounds. Infer the snapshot type before inspecting its annotations, including for a local record update. Each key obligation is (List.map Entity.key snapshot.collection).Nodup. Then take the relationships in selection order, per source before per target. Omit unrestricted directions. -/
@[invariant "Keys must be unique within each collection, even when no relationship is selected"]
def unique (collection : Collection) : Prop :=
  (collection.entries.map collection.key).Nodup

@[rule "A snapshot or step satisfies the declaration exactly when it satisfies every selected obligation"]
def satisfies (obligations : List Prop) (claim : Prop) : Prop :=
  claim ↔ ∀ p ∈ obligations, p

@[evidence "Three obligations can be proved and used in declaration order"]
theorem three (a b c : Prop) : satisfies [a,b,c] ((a ∧ b) ∧ c) := by
  unfold satisfies
  constructor
  · intro h p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact h.1.1
    · exact h.1.2
    · exact h.2
  · intro h
    exact ⟨⟨h a (by simp), h b (by simp)⟩, h c (by simp)⟩

run_meta do
  Lean.addDocStringCore ``satisfies ("Both domain_valid% snapshot [relationships] and domain_step% before after [lifecycles] produce Lean propositions. Use parentheses around a compound argument. The brackets are required. Keep repeated selections. Combine the obligations from left to right with ∧, without an extra True. With no obligations the result is True. A single obligation stands alone. Thus for three obligations h.1.2 proves the second.\n\n" ++
    "Fleet combines both expressions in a hire decision, proves an invariant by projection and selects both checks for the observer. Give the candidate snapshot an explicit type if Lean needs it to infer Decidable.\n\n```lean\n" ++
    (include_str "../Fixtures/Fleet.lean").trimAscii.toString ++
    "\n```\n\nRoster uses a single collection and two lifecycles. Its examples check the shape of the propositions by definitional equality, including repeated selections.\n\n```lean\n" ++
    (include_str "../Fixtures/Roster.lean").trimAscii.toString ++ "\n```")

structure Direction where
  bounds : Cardinality
  matchesPerEntity : List Nat

/-- Count matching entries for each source, including sources with zero matches. Count repeated entries separately, even for exactly one. Key uniqueness is a separate check. Then reverse the predicate and apply the other bounds per target. The two arguments of a relationship are explicit entities and the result is a proposition. Specify bounds by argument name in order.

Use Reglur.Domain.ManyToOne relation sources targets for exactly one and Reglur.Domain.CountsWithin { lower := minimum, upper := maximum } relation sources targets for other constrained bounds. For the reverse direction swap lists and use fun b a => relation a b. A proposition can name a relationship without a decision procedure. To evaluate it, supply Decidable for each pair and decidable key equality. -/
@[invariant "Both bounds are inclusive. No upper bound means no maximum. An empty source collection satisfies its direction."]
def cardinality (direction : Direction) : Prop :=
  ∀ count ∈ direction.matchesPerEntity, direction.bounds.minimum ≤ count ∧
    ∀ limit ∈ direction.bounds.maximum.toList, count ≤ limit

@[evidence "The count checker respects the minimum and any maximum, including zero"]
theorem accepted (bounds : Domain.Bounds) (count : Nat) (ok : bounds.accepts count) :
    cardinality ⟨⟨bounds.lower, bounds.upper⟩, [count]⟩ := by
  cases bounds with
  | mk lo hi => cases hi <;> simp_all [Domain.Bounds.accepts, cardinality]

structure Selection where
  collections : Nat
  directions : List Cardinality
  lifecycles : Nat

/-- domain_laws% observer [selections] checks keys in snapshot field order, then relationships, then lifecycles. Keep selection order within each group. For each relationship check per source before per target. Use the after-view. A many-to-one relationship requires exactly one target per source and imposes no reverse bound. Each selected lifecycle compares both views. Prefix each title with the observer display name and a colon. Derived checks have no source requirement: use null in checkSources. -/
@[rule "Generate one check per key, one per constrained direction and one per selected lifecycle"]
def checks (selection : Selection) (count : Nat) : Prop :=
  count = selection.collections + selection.lifecycles +
    (selection.directions.filter fun b => b.minimum != 0 || b.maximum.isSome).length

/-- domain_step% before after [lifecycles] uses the first snapshot’s type as the expected type of the second. Both must have the same domain type. For each selected lifecycle require Reglur.Domain.follows life Entity.key Entity.state before.collection after.collection = true. This requires decidable equality of keys and states. Reject a missing collection. Check snapshot validity separately. If a key occurs more than once in the earlier snapshot, every matching record must permit the change. A disappeared identity creates no obligation. Reappearance after absence counts as creation. -/
@[transition "A new identity starts in the initial state. A continuing identity may stay still or take one declared transition."]
def progress (before after : List Execution.Run) : Prop :=
  ∀ current ∈ after,
    ((∀ old ∈ before, old.number ≠ current.number) → current.status = Execution.progress.initial) ∧
    ∀ old ∈ before, old.number = current.number →
      old.status = current.status ∨ (old.status,current.status) ∈ Execution.progress.transitions

-- Exercise every state pair, including disappearance and creation with a reused number.
private def runs : List (List Execution.Run) :=
  [] :: [⟨1,"script",.waiting,1,0⟩,⟨1,"script",.passed,1,0⟩] ::
  [Execution.Status.waiting, .running, .notRun, .failed, .cutShort, .passed].flatMap fun status =>
    [1,2].map fun number => [⟨number,"script",status,1,0⟩]

instance (before after : List Execution.Run) : Decidable (progress before after) := by
  unfold progress; infer_instance

#guard runs.all fun before => runs.all fun after =>
  decide (progress before after) ==
    Domain.follows Execution.progress Execution.Run.number Execution.Run.status before after

private def snapshot : Observer DomainDefinition DomainDefinition where
  name := "declarations"
  sees := id

example : checks ⟨2, [⟨1,some 1⟩, ⟨0,none⟩, ⟨1,some 1⟩, ⟨0,none⟩], 0⟩
    (domain_laws% snapshot [sourceEntity, targetEntity]).length := by unfold checks; decide

end ReglurSpec.Validation.Snapshots
