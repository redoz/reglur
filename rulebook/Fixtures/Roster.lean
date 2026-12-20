import Reglur

namespace Roster

@[value]
inductive Availability where
  | free | busy
deriving DecidableEq

@[entity badge]
structure Worker where
  badge : Nat
  mentor : Nat
  shift : Availability
  training : Availability

@[domain]
structure Team where
  workers : List Worker

@[relationship (per trainee := .exactly 1) (per coach := .atMost 1)]
def trainedBy (trainee coach : Worker) : Prop := trainee.mentor = coach.badge

instance (a b : Worker) : Decidable (trainedBy a b) := by unfold trainedBy; infer_instance

@[lifecycle Worker.shift]
def work : Reglur.Lifecycle Availability where
  initial := .free
  terminal := []
  transitions := [(.free,.busy),(.busy,.free)]

@[lifecycle Worker.training]
def induction : Reglur.Lifecycle Availability where
  initial := .busy
  terminal := [.free]
  transitions := [(.busy,.free)]

def paired (t : Team) := domain_valid% t [trainedBy]
def scheduled (a b : Team) := domain_step% a b [work,induction]

-- A rulebook can state a requirement before it can decide it.
@[relationship .manyToOne]
def certified (trainee coach : Worker) : Prop :=
  ∀ n : Nat, n = trainee.mentor → n = coach.badge

def certification (t : Team) := domain_valid% t [certified]

example (t : Team) (h : certification t) : domain_valid% t [] := h.1
example (t : Team) : domain_valid% t [] ↔ (t.workers.map Worker.badge).Nodup := Iff.rfl
example (a b : Team) : domain_step% a b [] := trivial
example (a b : Team) : scheduled a b ↔
    (domain_step% a b [work]) ∧ (domain_step% a b [induction]) := Iff.rfl
example (a b : Team) : (domain_step% a b [work,induction,work]) ↔
    scheduled a b ∧ (domain_step% a b [work]) := Iff.rfl
example (t : Team) : (domain_valid% t [trainedBy,trainedBy]) ↔
    ((paired t ∧ Reglur.Domain.ManyToOne trainedBy t.workers t.workers) ∧
      Reglur.Domain.CountsWithin ⟨0,some 1⟩ (fun b a => trainedBy a b) t.workers t.workers) := Iff.rfl

end Roster
