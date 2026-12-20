import ReglurSpec.Lifecycles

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

structure Collection where
  Entity : Type
  Key : Type
  key : Entity → Key
  entries : List Entity

/-- domain_valid% snapshot [relationships] always checks every collection. It checks only the relationships in the list. Both ends of each selected relationship must occur in the snapshot type. -/
@[invariant "Keys must be unique within each collection, even when no relationship is selected"]
def unique (collection : Collection) : Prop :=
  (collection.entries.map collection.key).Nodup

structure Direction where
  bounds : Cardinality
  matchesPerEntity : List Nat

/-- Count matching entries for each source, including sources with zero matches. Count repeated entries separately, even for exactly one. Key uniqueness is a separate check. Then reverse the predicate and apply the other bounds per target. The two arguments of a relationship are explicit entities and the result is a proposition. Specify bounds by argument name in order. -/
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

/-- domain_step% before after [lifecycles] requires snapshots of the same domain type and checks only the selected lifecycles. Check snapshot validity separately. If a key occurs more than once in the earlier snapshot, every matching record must permit the change. A disappeared identity creates no obligation. Reappearance after absence counts as creation. -/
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
