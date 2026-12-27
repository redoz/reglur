import Reglur
import ReglurTests.Support

namespace ReglurTests.DecisionPublication

-- Titles need not distinguish the two bounds.
@[rule "Return the requested count."]
def upper (requested returned : Nat) : Prop := returned ≤ requested

@[rule "Return the requested count."]
def lower (requested returned : Nat) : Prop := requested ≤ returned

def bounds := rules_for% [lower, upper]

@[decision "The two bounds determine the count."]
def count : Reglur.Decision bounds := by
  refine ⟨id, ?_⟩
  intro requested returned
  simp [bounds, Reglur.Rules.permits]
  omega

run_meta do
  let catalog ← Reglur.Sugar.catalogFor `ReglurTests.DecisionPublication [] #[] #[]
  let book := Reglur.Reader.Book.index (Lean.Json.mkObj [("catalog", catalog)])
  let #[proof] := book.items "proof"
    | throwError "expected one decision proof"
  let names := #[(``lower).toString, (``upper).toString]
  unless proof.getObjValD "id" == .str (``count).toString
      && proof.getObjValD "targets" == Lean.toJson names
      && proof.getObjValD "decision" == .bool true && proof.getObjValD "answerType" == .str "Nat"
      && (Reglur.Reading.exhaustiveProofs #[proof] names).isEmpty do
    throwError "unexpected decision proof: {proof}"
  let html := (Reglur.Reader.contents book).2.render
  unless html.contains "exactly one answer" && html.contains "answer type"
      && html.contains "Governing rules" && html.contains "href=\"#R01\""
      && html.contains "href=\"#R02\"" && (html.splitOn "href=\"#P01\"").length == 3 do
    throwError "missing decision explanation or rule links"
  let .ok audit := Reglur.Audit.report book {} #[] 0 0 false
    | throwError "could not audit the decision"
  unless audit.requirements.size == 2
      && audit.requirements.all (fun r => r.proofs == #["P01"] && r.gap) do
    throwError "each rule should have a model proof and no implementation evidence"

namespace Responses

abbrev Flag := Bool

@[rule "Return the input flag."]
def echo (input answer : Flag) : Prop := answer = input

def flags := rules_for% [echo]

@[decision "The flag is determined."]
def flag : Reglur.Decision flags := by
  refine ⟨id, ?_⟩
  simp [flags, Reglur.Rules.permits]

-- A singleton answer is unique even when no condition applies.
@[rule "Allow any answer."]
def unrestricted (_ : Bool) (_ : Unit) : Prop := True

def units := rules_for% [unrestricted]

@[decision "There is only one possible value."]
def singleton : Reglur.Decision units := by
  refine ⟨fun _ => (), ?_⟩
  simp [units, Reglur.Rules.permits]

run_meta do
  let catalog ← Reglur.Sugar.catalogFor `ReglurTests.DecisionPublication.Responses [] #[] #[]
  let book := Reglur.Reader.Book.index (Lean.Json.mkObj [("catalog", catalog)])
  let links := Reglur.Reading.exhaustiveProofs (book.items "proof")
  unless links #[(``echo).toString] == #[(``flag).toString]
      && (links #[(``unrestricted).toString]).isEmpty do
    throwError "only the two-alternative decision proves the response conditions exhaustive"

end Responses

-- This certificate is valid for its own predicate, but borrows a real rule's name and title.
def forged : Reglur.Rules Nat Nat :=
  ⟨[⟨``upper, "Return the requested count.", fun n r => decide (r = n + 1)⟩]⟩

def successor : Reglur.Decision forged := by
  refine ⟨Nat.succ, ?_⟩
  simp [forged, Reglur.Rules.permits]

#fails_with "must check the propositions"
  attribute [decision "A false attribution"] successor
#end

#fails_with "proof depends on"
  axiom assumed : Reglur.Decision bounds
  @[decision "An assumption"]
  noncomputable def untrusted : Reglur.Decision bounds := assumed
#end

#fails_with "must be executable"
  @[decision "A non-executable choice"]
  noncomputable def chosen : Reglur.Decision bounds := Classical.choice ⟨count⟩
#end

#fails_with "named `rules_for%`"
  @[decision "Inline selection"]
  def inlineSelection : Reglur.Decision (rules_for% [lower, upper]) := count
#end

#fails_with "must have type `Reglur.Decision rules`"
  attribute [decision "Only a selection"] bounds
#end

#fails_with "outside the book"
  @[decision "Missing both rules"]
  def Other.copy : Reglur.Decision bounds := count
  run_meta do
    discard <| Reglur.Sugar.catalogFor `ReglurTests.DecisionPublication.Other [] #[] #[]
#end

end ReglurTests.DecisionPublication
