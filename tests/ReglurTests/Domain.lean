import ReglurTests.Banking
import ReglurTests.Support

namespace Banking

instance (a : Account) (c : Customer) : Decidable (ownership a c) := by
  unfold ownership
  infer_instance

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
example : ¬domain_valid% ({ bank with accounts := [current, paid] }) [ownership] := by decide
example : ¬domain_valid% ({ bank with customers := [john] }) [ownership] := by decide
example : domain_valid% ({ bank with customers := [john] }) [] := by decide

@[domain]
structure Ledger where
  accounts : List Account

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
example : ¬domain_valid% bank [matchesEveryone] := by
  unfold Reglur.Domain.ManyToOne matchesEveryone
  decide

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
