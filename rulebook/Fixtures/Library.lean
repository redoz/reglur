import Reglur

namespace Library
open Reglur.Scenario

@[value]
inductive Stage where
  | available | lent | retired
deriving DecidableEq, Repr, Inhabited, Lean.FromJson

@[value]
structure Limit where
  minimum : Nat
  maximum : Option Nat
deriving DecidableEq, Lean.FromJson

def Limit.possible (l : Limit) := l.minimum ≤ l.maximum.getD l.minimum

@[entity code]
structure Branch where
  code : Nat
  shelves : List Nat
  mainShelf : Nat
  loans : Limit
deriving DecidableEq, Lean.FromJson

@[entity number]
structure Copy where
  number : Nat
  branch : Nat
  stage : Stage
  days : Nat
  allowance : Nat
deriving DecidableEq, Lean.FromJson

@[relationship .manyToOne]
def housedAt (copy : Copy) (branch : Branch) : Prop :=
  copy.branch = branch.code

@[relationship (per branch := .between 0 8) (per copy := .atLeast 1)]
def displayed (branch : Branch) (copy : Copy) : Prop :=
  copy.number ∈ branch.shelves

@[relationship (per earlier := .atMost 1) (per later := .any)]
def replacement (earlier later : Copy) : Prop :=
  earlier.number + 1 = later.number

instance (c : Copy) (b : Branch) : Decidable (housedAt c b) := by unfold housedAt; infer_instance
instance (b : Branch) (c : Copy) : Decidable (displayed b c) := by unfold displayed; infer_instance
instance (c d : Copy) : Decidable (replacement c d) := by unfold replacement; infer_instance

@[domain]
structure Catalogue where
  branches : List Branch
  copies : List Copy
deriving DecidableEq, Lean.FromJson

namespace Lending
chapter "Lending"

@[lifecycle Copy.stage]
def circulation : Reglur.Lifecycle Stage where
  initial := .available
  terminal := [.retired]
  transitions := [(.available,.lent), (.lent,.available), (.available,.retired)]

@[invariant "Identify every copy"]
def identified (copies : List Copy) := (copies.map (·.number)).Nodup

@[invariant "Retired copies have no days left"]
def expired (copy : Copy) : Prop := copy.stage = .retired → copy.days = 0

@[invariant "Use the full allowance on loan"]
def allowance (copy : Copy) : Prop := copy.stage = .lent → copy.days = copy.allowance

@[invariant "Available copies have no loan time"]
def available (book : Catalogue) : Prop :=
  ∀ c ∈ book.copies, c.stage = .available → c.days = 0

@[transition "Keep every branch with its shelves"]
def keep (before after : List Branch) : Prop :=
  ∀ old ∈ before, ∃ new ∈ after, new.code = old.code ∧ new.shelves = old.shelves

@[transition "A day of lending cannot extend the loan"]
def elapsed (before after : Copy) : Prop := after.days ≤ before.days

end Lending

inductive Answer where
  | accepted | rejected | pending
deriving DecidableEq, Repr

namespace Intake
chapter "Intake"

@[rule "Identify branches uniquely"]
def unique (book : Catalogue) (response : Answer) : Prop :=
  response ≠ .rejected → (book.branches.map (·.code)).Nodup

@[rule "Include the main shelf"]
def mainShelf (book : Catalogue) (response : Answer) : Prop :=
  response ≠ .rejected → ∀ b ∈ book.branches, b.mainShelf ∈ b.shelves

@[rule "Use a listed branch"]
def listed (book : Catalogue) (response : Answer) : Prop :=
  response ≠ .rejected → ∀ c ∈ book.copies, c.branch ∈ book.branches.map (·.code)

@[rule "Allow a possible range"]
def feasible (book : Catalogue) (response : Answer) : Prop :=
  response ≠ .rejected → ∀ b ∈ book.branches, b.loans.possible

def valid (book : Catalogue) : Prop :=
  (book.branches.map (·.code)).Nodup ∧ ∀ b ∈ book.branches, b.mainShelf ∈ b.shelves

@[rule "Accept a valid catalogue"]
def accept (book : Catalogue) (response : Answer) : Prop :=
  valid book → response = .accepted

structure Request where
  choices : List Stage
  candidates : List Branch

@[rule "Wait for a choice"]
def empty (request : Request) (response : Answer) : Prop :=
  request.choices = [] → response = .pending

@[rule "Choose an available copy"]
def eligible (request : Request) (response : Answer) : Prop :=
  Stage.available ∈ request.choices ∧ Stage.retired ∉ request.choices → response = .accepted

@[rule "Reject inconsistent choices"]
def clash (request : Request) (response : Answer) : Prop :=
  Stage.lent ∈ request.choices ∧ Stage.retired ∈ request.choices → response = .rejected

@[rule "Do not invent branches"]
def known (request : Request) (result : List Branch) : Prop :=
  ∀ b ∈ result, b.code ∈ request.candidates.map (·.code)

@[rule "Keep the proposed branches"]
def retain (request : Request) (result : List Branch) : Prop :=
  Lending.keep request.candidates result
end Intake

structure Model where
  stage : Stage := .available
deriving DecidableEq

@[action "lend"]
def Model.lend (_ : Model) : Reglur.Outcome Model Answer String :=
  ⟨.accepted, [], ⟨.lent⟩⟩

declare_actions

@[observer]
def catalogue : Reglur.Observer Model Catalogue where
  name := "library catalogue"
  sees m := ⟨[⟨1,[1],1,⟨0,none⟩⟩],[⟨1,1,m.stage,0,0⟩]⟩

@[scenario "Lend the first copy"]
def loan : Scenario Unit := do lend

declare_rulebook "Library" where
  participants := some {
    system := "Library"
    requester := fun _ => some { role := "Librarian" }
    notification := fun message => ⟨{ role := "Reader" }, message⟩ }
  laws := domain_laws% catalogue [housedAt,Lending.circulation,displayed,replacement]
end Library
