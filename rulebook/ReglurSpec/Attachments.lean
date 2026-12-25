import ReglurSpec.Evidence

namespace ReglurSpec.Evidence

inductive Need where
  | driver
  | either
deriving DecidableEq

/--
Use `--require-driver NAME` for a requirement that needs a readable SUT
result. Use `--require-evidence NAME` to accept either a readable result
or an inspection of generated output. Repeat the option for more declarations.
Use `*` to cover the whole inventory. Reject unknown names before the run.
Missing required evidence makes the audit incomplete even if a requirement
has no check at all. A disagreement still takes precedence.
-/
@[rule "An evidence obligation must be satisfied by the requested kind of evidence on that requirement."]
def obligation (input : Need × Bool × Bool) (met : Bool) : Prop :=
  let (need, driver, inspected) := input
  met = (driver || (need == .either && inspected))

#guard (rules_for% [obligation]).permits (.either, false, true) true
#guard (rules_for% [obligation]).permits (.driver, false, true) false
#guard (rules_for% [obligation]).permits (.either, false, false) false

structure OutsideResults where
  expected : List (String × String)
  reported : List (String × String × String)

/--
An outside suite may test a broader clause in a chapter or supply context
for one named requirement. Attach the clauses, their groups and the named
results with `--external FILE`. Use the suite and group names together.
Several clauses can cite the same group. Each result names the test, gives
its outcome and links to its source. Use the test name as its identity
unless the suite supplies a separate identifier. This lets two parameter
sets share a display name without merging their results.

Reject unknown chapters and requirements, blank names, empty clauses,
duplicate results, groups with no results and results without a clause.
Accept only HTTPS source links. Treat every field as public, including in
a redacted audit. Publish the attachment separately. It
cannot count as a model check, proof, inspection or driver evaluation.
-/
@[rule "Every cited outside group must have results and every result must belong to a cited group. A test identity may occur only once in its group."]
def outsideGroups (input : OutsideResults) (accepted : Bool) : Prop :=
  let groups := input.reported.map fun (suite, group, _) => (suite, group)
  accepted
    = decide
      (input.reported.Nodup ∧ input.expected ≠ [] ∧ (∀ key ∈ input.expected, key ∈ groups)
        ∧ (∀ key ∈ groups, key ∈ input.expected))

private def checkout : OutsideResults :=
  ⟨[("UI", "checkout")], [("UI", "checkout", "card"), ("UI", "checkout", "cash")]⟩

#guard (rules_for% [outsideGroups]).permits checkout true
#guard (rules_for% [outsideGroups]).permits { checkout with reported := [] } false
#guard (rules_for% [outsideGroups]).permits { checkout with expected := [("API", "checkout")] }
  false
#guard (rules_for% [outsideGroups]).permits
  { checkout with reported := checkout.reported ++ checkout.reported } false

/--
Preserve the driver status. Report the external status separately. For the
command as a whole, a failure takes precedence over incomplete work.
-/
@[rule "A failed outside test must report a failure. A skipped test without any failures must report incomplete work."]
def externalStatus (outcomes : List String) (status : Nat) : Prop :=
  status
    = if outcomes.contains "failed" then
        1
      else if outcomes.contains "skipped" then
        2
      else
        0

#guard (rules_for% [externalStatus]).permits ["skipped", "failed"] 1
#guard (rules_for% [externalStatus]).permits ["passed", "skipped"] 2
#guard (rules_for% [externalStatus]).permits ["passed"] 0

end ReglurSpec.Evidence
