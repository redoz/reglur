import ReglurTests.Banking
import ReglurTests.Support

namespace Banking

-- Use the metadata from another module, as a chapter would.
def jane : Customer := ⟨1, "Jane"⟩
def john : Customer := ⟨2, "John"⟩
def current : Account := ⟨101, jane.id, ⟨100⟩⟩
def savings : Account := ⟨102, jane.id, ⟨50⟩⟩
def paid : Account := { current with balance := ⟨70⟩ }

-- One customer owns both accounts, the other owns none.
def bank : Bank := ⟨[jane, john], [current, savings]⟩
example : domain_valid% bank [ownership] := by decide

-- A balance change makes a different record, not another account.
example : current ≠ paid := by decide
example : ¬ domain_valid% ({ bank with accounts := [current, paid] }) [ownership] := by decide
example : ¬ domain_valid% ({ bank with customers := [john] }) [ownership] := by decide
example : domain_valid% ({ bank with customers := [john] }) [] := by decide

@[domain]
structure Ledger where
  accounts : List Account

example (l : Ledger) : domain_valid% l [] ↔ (l.accounts.map Account.number).Nodup := Iff.rfl
example (a b : Ledger) : domain_step% a b [] := trivial

-- A proposition can use a relationship without a decision procedure.
open scoped Classical in
@[relationship (per first := .exactly 1) (per second := .atMost 1)]
def sameAccount (first second : Account) : Prop := ∀ n : Nat, n = first.number → n = second.number

#fails_with "failed to synthesize"
  example : Decidable (sameAccount current paid) := inferInstance
#end

example (l : Ledger) (h : domain_valid% l [sameAccount]) : domain_valid% l [] := h.1.1
example (l : Ledger)
    : domain_valid% l [sameAccount, sameAccount]
      ↔ ((domain_valid% l [sameAccount])
          ∧ Reglur.Domain.ManyToOne sameAccount l.accounts l.accounts)
        ∧ Reglur.Domain.CountsWithin ⟨0, some 1⟩
          (fun b a => sameAccount a b)
          l.accounts l.accounts :=
  Iff.rfl

#fails_with "no collection of `Banking.Customer`"
  def missingOwners (ledger : Ledger) : Prop := domain_valid% ledger [ownership]
#end

#fails_with "more than one list"
  @[domain]
  structure Split where
    active : List Account
    closed : List Account
#end

@[relationship .manyToOne]
def matchesEveryone (_ : Account) (_ : Customer) : Prop := True

-- Having at least one match isn't enough.
example : ¬ domain_valid% bank [matchesEveryone] := by decide

@[relationship .manyToOne]
def fundedAccountOf (a : Account) (c : Customer) : Prop := ownership a c ∧ a.balance.pennies > 0

#guard fundedAccountOf current jane
#guard ¬ fundedAccountOf current john

instance manual (a : Account) (c : Customer) : Decidable (fundedAccountOf a c) := by
  unfold fundedAccountOf
  infer_instance

#guard_expr (inferInstance : Decidable (fundedAccountOf current jane)) = manual current jane

#fails_with "identity field"
  @[entity missing]
  structure Invalid where
    number : Nat
#end

#fails_with "must be tagged"
  @[relationship .manyToOne]
  def wrongTarget (_ : Account) (_ : Money) : Prop := True
#end

end Banking
