import ReglurSpec.Lifecycles

namespace ReglurSpec.Validation.Snapshots
open Reglur

chapter "Laws derived from a domain" where
  description := "Use @[value] on a structure or inductive type that uses Lean equality for comparison. If one field identifies each instance of a structure, use @[entity key]. A @[domain] snapshot is a structure with one List per included entity type. These types must have no parameters or indices. Reject other snapshot fields and repeated entity types."

inductive Bound where
  | exactly (n : Nat)
  | atLeast (n : Nat)
  | atMost (n : Nat)
  | between (lo hi : Nat)
  | any

/--
For @[relationship (per order := .exactly 1) (per customer := .any)], name the arguments order and customer, in that order. This example is equivalent to @[relationship .manyToOne]. The source and target can have the same type.
-/
@[rule "Reglur must interpret each directional bound independently. If the upper limit is below the lower limit, Reglur must reject the range."]
def bounds (written : Bound) (accepted : Option Cardinality) : Prop :=
  accepted
    = match written with
      | .exactly n => some ⟨n, some n⟩
      | .atLeast n => some ⟨n, none⟩
      | .atMost n => some ⟨0, some n⟩
      | .between lo hi => if lo ≤ hi then some ⟨lo, some hi⟩ else none
      | .any => some ⟨0, none⟩

inductive AnnotationIssue where
  | grammar
  | inductiveType
  | closedType
  | identity
  | structureExpected
  | listField
  | entityExpected
  | repeatedCollection
  | signature
  | argumentNames
  | sourceRange
  | targetRange
  | unknownField
  | owner
  | projection
  | lifecycleType
  | stateType
  | enumeration
  | unknownState
  | terminalEdge
  | unreachable
  | missingExit
  | scope
  | duplicate
deriving DecidableEq

inductive AttributeToken where
  | word (text : String)
  | identifier
  | numeral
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

/--
After any scope modifier, read the tokens of one attribute. Use word for fixed keywords and punctuation. Use identifier for a Lean ident, including a qualified or quoted name. Use numeral for a Lean num. Omit whitespace, comments and the enclosing attribute brackets. Parse the attribute before checking the declaration.
-/
@[rule "A domain annotation must supply exactly the arguments that its syntax requires."]
def annotationSyntax (tokens : List AttributeToken) (accepted : Bool) : Prop :=
  accepted = domainSyntax tokens

inductive IssueLocation where
  | token
  | attribute
  | field
  | firstBound
  | secondBound
deriving DecidableEq

@[rule "Reglur must report errors at the unexpected token, unresolved field or reversed bound. For other errors, Reglur must identify the annotation name."]
def annotationLocation (issue : AnnotationIssue) (location : IssueLocation) : Prop :=
  location
    = match issue with
      | .grammar => .token
      | .unknownField => .field
      | .sourceRange => .firstBound
      | .targetRange => .secondBound
      | _ => .attribute

inductive FieldShape where
  | other
  | unregistered
  | collection (entity : String)

inductive TypeRole where
  | value
  | entity (directKey : Bool)
  | snapshot (fields : List FieldShape)

def collectionIssue (seen : List String) : List FieldShape → Option AnnotationIssue
  | [] => none
  | .other :: _ => some .listField
  | .unregistered :: _ => some .entityExpected
  | .collection name :: rest =>
    if seen.contains name then some .repeatedCollection else collectionIssue (name :: seen) rest

def typeIssue (inductiveDecl closed record : Bool) (role : TypeRole) : Option AnnotationIssue :=
  if !inductiveDecl then
    some .inductiveType
  else if !closed then
    some .closedType
  else
    match role with
    | .value => none
    | .entity key => if record && key then none else some .identity
    | .snapshot fields => if record then collectionIssue [] fields else some .structureExpected

structure TypeDeclaration where
  inductiveDecl : Bool
  closed : Bool
  record : Bool
  role : TypeRole

/--
Write @[value], @[entity key] or @[domain]. The declaration itself must define an inductive type, which
can be a structure. Its type must be Type. It must have no parameters or indices. Do not unfold aliases.
A value need not be a record. An entity must be a structure. For the key, supply one identifier that
names a direct field. Do not use a computed property or an inherited projection. This check permits any
key type.

A snapshot must be a structure. An empty snapshot is valid. For each direct field, inspect the
elaborated projection result without unfolding aliases. First, require List E with a named constant E.
Next, check that E already has an entity annotation. Then check that no earlier field contains a
collection of E. Field defaults do not affect these checks.
-/
@[rule "Reglur must check the declared type before the identity field or snapshot collections. It must complete each collection check in field order."]
def domainType (input : TypeDeclaration) (issue : Option AnnotationIssue) : Prop :=
  issue = typeIssue input.inductiveDecl input.closed input.record input.role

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

def relationshipIssue (binary sourceEntity targetEntity : Bool) (limits : Directions)
    : Option AnnotationIssue :=
  if !binary then
    some .signature
  else if !sourceEntity || !targetEntity then
    some .entityExpected
  else
    match limits with
    | .manyToOne => none
    | .named ordered a b =>
      if !ordered then
        some .argumentNames
      else if reversedRange a then
        some .sourceRange
      else if reversedRange b then
        some .targetRange
      else
        none

/--
Write @[relationship .manyToOne] or @[relationship (per x := bound) (per y := bound)]. No other shorthand exists. A bound is .any, .exactly n, .atLeast n, .atMost n or .between lo hi. Use Lean natural numeral tokens for the numbers. Do not use expressions. The relationship must have exactly two explicit binders of named constant types. It must return Prop. Check the source entity before the target without unfolding aliases. This check requires neither a body nor a decision procedure. The shorthand permits anonymous arguments. For named directions, use distinct binder names. Supply the two matching identifiers in binder order. Report the first reversed range at its dot.
-/
@[rule "Reglur must check the relationship signature and endpoints before argument names. It must then check the source limit before the target limit."]
def relationshipDeclaration (input : RelationshipShape) (issue : Option AnnotationIssue) : Prop :=
  issue = relationshipIssue input.binary input.sourceEntity input.targetEntity input.limits

inductive DecisionSource where
  | supplied
  | inferred
  | proofOnly
deriving DecidableEq

/--
For example, `Courses.belongsTo` compares a seat's order number with an order's number.
Lean can decide this equality for any pair, so the definition alone suffices for
`by decide` and for checks on observations. A relationship without a decision
procedure can still appear in a proposition.
-/
@[rule "Use the author's decision procedure for a relationship when supplied. Otherwise infer one when Lean can decide the body for every pair."]
def relationshipDecision (available : Bool × Bool) (source : DecisionSource) : Prop :=
  let (supplied, decidableBody) := available
  source
    = if supplied then
        .supplied
      else if decidableBody then
        .inferred
      else
        .proofOnly

#guard Id.run do
  let accepts := (rules_for% [relationshipDecision]).permits
  return accepts (true, true) .supplied && ! accepts (true, true) .inferred
    && accepts (true, false) .supplied && accepts (false, true) .inferred
    && accepts (false, false) .proofOnly && ! accepts (false, false) .inferred

structure Annotation where
  contents : Option AnnotationIssue
  globalScope : Bool
  occupied : Bool

/--
Check each annotation when the author declares it, before any use or rulebook assembly. This includes annotations that the author adds later with attribute. Check attributes in written order. Lean reports syntax errors at the unexpected token. Resolve a lifecycle field at its identifier. Except for syntax errors, unresolved fields and reversed ranges, report the first cause at the attribute name. Only global annotations qualify. The five domain annotations compete for one role.
-/
@[rule "Reglur must check the annotation contents before its scope. It must check scope before competing domain annotations."]
def annotationResult (input : Annotation) (issue : Option AnnotationIssue) : Prop :=
  issue
    = (input.contents.orElse fun _ =>
      if !input.globalScope then
        some .scope
      else if input.occupied then
        some .duplicate
      else
        none)

structure StateStatus where
  reachable : Bool
  terminal : Bool
  outgoing : Bool

def stateIssue : List StateStatus → Option AnnotationIssue
  | [] => none
  | s :: rest =>
    if !s.reachable then
      some .unreachable
    else if !s.terminal && !s.outgoing then
      some .missingExit
    else
      stateIssue rest

inductive EdgeStatus where
  | unreadable
  | leavesTerminal
  | allowed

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
  if !shape.resolved then
    some .unknownField
  else if !shape.entityOwner then
    some .owner
  else if !shape.directField then
    some .projection
  else if !shape.lifecycle then
    some .lifecycleType
  else if !shape.sameState then
    some .stateType
  else if !shape.enumeration then
    some .enumeration
  else if !shape.knownStartAndLists then
    some .unknownState
  else
    graphIssue shape.states shape.edges

/--
Write @[lifecycle Entity.field] with one Lean identifier. Resolve it without overloading. Its owner must be an entity. The field must be a direct projection. Require the exact type Reglur.Lifecycle S for a named S. The field must declare S as its result type. Do not unfold type aliases. S must be an inductive enumeration whose constructors take no arguments. The @[value] annotation is optional. At build time, reduce the initial state, then the terminal list and its elements, then the transition list. For each edge, read both constructors before checking its source. Preserve repeated terminal states and edges. Check states in constructor order. For each state, check reachability before checking whether it needs an exit. A lifecycle can contain cycles.
-/
@[rule "Reglur must check the lifecycle field before the graph. Before checking reachability and exits, Reglur must reject transitions from terminal states."]
def lifecycleDeclaration (shape : LifecycleShape) (issue : Option AnnotationIssue) : Prop :=
  issue = lifecycleIssue shape

inductive DomainUse where
  | valid
  | step
  | laws
deriving DecidableEq

inductive SelectedName where
  | unknown
  | ambiguous
  | other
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
  | observer
  | differentTypes
  | snapshot
  | unknown (position : Nat)
  | ambiguous (position : Nat)
  | role (position : Nat)
  | collection (position : Nat) (entity : String)
  | equality
  | decision
  | decoder
deriving DecidableEq

inductive SelectionSite where
  | expression
  | observer
  | item (position : Nat)
deriving DecidableEq

/--
Count from one in the original list, including repetitions. Use these positions even when the law generator groups selections by role. Report expression errors at the opening macro name. The Lean parser reports syntax errors, such as a trailing comma, at the unexpected token.
-/
@[rule "For name, role or missing collection errors, Reglur must identify the selected identifier. For an invalid observer, Reglur must identify the observer argument."]
def selectionLocation (issue : SelectionIssue) (site : SelectionSite) : Prop :=
  site
    = match issue with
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
  | .relation a b .. => ([a, b].find? (! included.contains ·)).map (.collection position ·)
  | .life entity equality =>
    if ! included.contains entity then
      some (.collection position entity)
    else if !equality then
      some .equality
    else
      none
  | _ => none

def selectionIssue (request : DomainRequest) : Option SelectionIssue := Id.run do
  let entries := request.selected.zipIdx
  if request.use = .step && !request.sameType then return some .differentTypes
  if request.use = .laws then
    if !request.observer then return some .observer
    if let some error := entries.findSome? (nameIssue .laws) then return some error
  let some collections := request.collections
    | return some .snapshot
  let rows := collections.map Prod.fst
  if request.use ≠ .laws then
    return entries.findSome? fun entry =>
      (nameIssue request.use entry).orElse fun _ => requiredRows rows entry
  let (relations, lives) :=
    entries.partition fun e =>
      match e.1 with
      | .relation .. => true
      | _ => false
  if let some error := relations.findSome? (requiredRows rows) then return some error
  for (_, decidable) in collections do
    if !decidable then return some .decision
    if !request.decoder then return some .decoder
  if relations.any (fun e =>
      match e.1 with
      | .relation _ _ true false => true
      | _ => false) then
    return some .decision
  return lives.findSome? (requiredRows rows)

/--
Write `domain_valid% snapshot [relationships]`, `domain_step% before after [lifecycles]` or
`domain_laws% observer [relationships and lifecycles]`. Each argument is one Lean term at maximum
precedence. Parenthesise a compound term. Use a comma-separated list of identifiers without a trailing
comma. The list can be empty. Keep repetitions. Before selection checks, Lean reports syntax and
argument elaboration errors at their source.

For a step, use the first snapshot's type as the expected type of the second. Then require
definitionally equal types. Reduce the snapshot type to weak head normal form. If collections has no
value, the type lacks @[domain]. An empty list indicates a valid empty domain. For a proposition, check
the domain before any name. Resolve each global identifier without overloading. Before moving to the
next identifier, check its role and required collections. Even if both directions use .any, require the
source collection before the target collection. A lifecycle requires its entity collection. Equality
must be decidable for both keys and states.

For laws, require an expression of type Reglur.Observer M V. The observer need not be registered. Before
checking V, resolve and classify every selection from left to right. Before building any executable
check, check all relationship collections in selection order. Process each key in field order, then each
constrained direction. For each obligation, first require Decidable for that obligation. Then require
Lean.FromJson V. Each collection pairs the entity name with a flag that indicates whether Lean can
decide key uniqueness. An empty domain with no obligations needs neither Decidable nor Lean.FromJson V.
Only then check lifecycle collections and equality. A predicate without a decision procedure can still
appear in a proposition or an unconstrained relationship.

A local binder does not hide a global selection. If two open namespaces supply a name, qualify it even
when only one declaration has the required role.
-/
@[rule "For propositions, Reglur must check selections in order. For outside laws, Reglur must check all names, then snapshot obligations, then lifecycles."]
def firstSelectionIssue (request : DomainRequest) (issue : Option SelectionIssue) : Prop :=
  issue = selectionIssue request

structure Collection where
  Entity : Type
  Key : Type
  key : Entity → Key
  entries : List Entity

/--
`domain_valid% snapshot [relationships]` always checks every collection. It checks only the relationships in the list. Even for unrestricted bounds, the snapshot type must include both ends of each selected relationship. Even for a local record update, infer the snapshot type before inspecting its annotations. Each key obligation is `(List.map Entity.key snapshot.collection).Nodup`. Then process relationships in selection order. For each relationship, check the source direction before the target direction. Omit unrestricted directions.
-/
@[invariant "Even with no selected relationships, keys must be unique within each collection."]
def unique (collection : Collection) : Prop := (collection.entries.map collection.key).Nodup

/--
`domain_valid% snapshot [relationships]` and `domain_step% before after [lifecycles]`
produce propositions. Keep the brackets even for an empty selection. Put compound
arguments in parentheses. Combine obligations from left to right with ∧. With no
obligations the result is True. A single obligation stands alone. Keep repetitions.

In the course example, `Orders.assigned` checks two identity keys and both directions
of `belongsTo`. The proof `Orders.identities` extracts both key checks with `valid.1.1`.
Use `Orders.checkout` and `Enrolment.access` together to check both histories.
-/
@[rule "A snapshot or step satisfies the declaration exactly when it satisfies every selected obligation."]
def satisfies (obligations : List Prop) (claim : Prop) : Prop := claim ↔ ∀ p ∈ obligations, p

@[evidence "The conjunction of three obligations preserves their declaration order."]
theorem three (a b c : Prop) : satisfies [a, b, c] ((a ∧ b) ∧ c) := by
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

open Courses in
example (a b : Register)
    : domain_step% a b [Orders.checkout, Enrolment.access, Orders.checkout]
      ↔ (domain_step% a b [Orders.checkout, Enrolment.access])
        ∧ (domain_step% a b [Orders.checkout]) :=
  Iff.rfl

example (r : Courses.Register)
    : domain_step% r ({} : Courses.Register) [Courses.Orders.checkout] := by
  unfold Reglur.Domain.follows
  rfl

structure Direction where
  bounds : Cardinality
  matchesPerEntity : List Nat

/--
Count matching entries for each source, including sources with zero matches. Even if the bound requires exactly one match, count repeated entries separately. Check key uniqueness separately. Then reverse the predicate. Apply the other bounds to each target. A relationship takes two explicit entity arguments and returns a proposition. Specify bounds by argument name in argument order.

For exactly one match, use Reglur.Domain.ManyToOne relation sources targets. For other constrained bounds, use Reglur.Domain.CountsWithin { lower := minimum, upper := maximum } relation sources targets. For the reverse direction, swap the lists. Use fun b a => relation a b. Evaluating a snapshot requires decidable key equality and a decision procedure for each constrained relationship.
-/
@[invariant "Each match count must meet the inclusive minimum and any inclusive maximum. An empty source collection satisfies its direction."]
def cardinality (direction : Direction) : Prop :=
  ∀ count ∈ direction.matchesPerEntity,
    direction.bounds.minimum ≤ count ∧ ∀ limit ∈ direction.bounds.maximum.toList, count ≤ limit

@[evidence "Every count that the checker accepts meets the minimum and any maximum, including zero."]
theorem accepted (bounds : Domain.Bounds) (count : Nat) (ok : bounds.accepts count)
    : cardinality ⟨⟨bounds.lower, bounds.upper⟩, [count]⟩ := by
  cases bounds with
  | mk lo hi => cases hi <;> simp_all [Domain.Bounds.accepts, cardinality]

structure Selection where
  collections : Nat
  directions : List Cardinality
  lifecycles : Nat

/--
`domain_laws% observer [selections]` checks keys in snapshot field order, then relationships, then lifecycles. Keep selection order within each group. For each relationship, check the source direction before the target direction. Use the view after the step for keys and relationships. A many-to-one relationship requires exactly one target per source. It imposes no reverse bound. Each selected lifecycle compares both views. Prefix each title with the observer display name and a colon. Derived checks have no source requirement. For these checks, use null in checkSources.
-/
@[rule "Reglur must generate one check per key, one per constrained direction and one per selected lifecycle."]
def checks (selection : Selection) (count : Nat) : Prop :=
  count
    = selection.collections + selection.lifecycles
      + (selection.directions.filter fun b => b.minimum != 0 || b.maximum.isSome).length

/--
`domain_step% before after [lifecycles]` uses the first snapshot's type as the expected type of the second. Both snapshots must have the same domain type. For each selected lifecycle, require `Reglur.Domain.follows life Entity.key Entity.state before.collection after.collection = true`. This requires decidable equality of keys and states. Reject a missing collection. Check snapshot validity separately. If a key occurs more than once in the earlier snapshot, every matching record must permit the change. If an identity disappears, it creates no obligation. If it reappears after an absence, treat it as new.
-/
@[transition "A new identity must start in the initial state. A continuing identity must keep its state or follow one declared transition."]
def progress (before after : List Execution.Run) : Prop :=
  ∀ current ∈ after,
    ((∀ old ∈ before, old.number ≠ current.number) → current.status = Execution.progress.initial)
      ∧ ∀ old ∈ before,
        old.number = current.number
          → old.status = current.status
            ∨ (old.status, current.status) ∈ Execution.progress.transitions

-- Check every state pair, including disappearance and creation with a reused number.
private def runs : List (List Execution.Run) :=
  [] :: [⟨1, "script", .waiting, 1, 0⟩, ⟨1, "script", .passed, 1, 0⟩]
    :: [Execution.Status.waiting, .running, .notRun, .failed, .cutShort, .passed].flatMap
      fun status => [1, 2].map fun number => [⟨number, "script", status, 1, 0⟩]

instance (before after : List Execution.Run) : Decidable (progress before after) := by
  unfold progress; infer_instance

#guard runs.all fun before =>
  runs.all fun after =>
    decide (progress before after)
      == Domain.follows Execution.progress Execution.Run.number Execution.Run.status before after

private def snapshot : Observer DomainDefinition DomainDefinition where
  name := "declarations"
  sees := id

example
    : checks ⟨2, [⟨1, some 1⟩, ⟨0, none⟩, ⟨1, some 1⟩, ⟨0, none⟩], 0⟩
      (domain_laws% snapshot [sourceEntity, targetEntity]).length := by
  unfold checks; decide

end ReglurSpec.Validation.Snapshots
