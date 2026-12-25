import Reglur

namespace Banking

/-- All accounts are in euros. Amounts are whole euro cents. -/
abbrev EuroCents := Nat
abbrev AccountNumber := Nat

@[entity name]
structure Customer where
  name : String
deriving Repr, DecidableEq, Lean.FromJson

inductive Status where
  | active
  | hold
  | closed
deriving Repr, DecidableEq, Lean.FromJson

@[entity accountNumber]
structure Account where
  accountNumber : AccountNumber
  owner : String
  balance : EuroCents
  status : Status := .active
deriving Repr, DecidableEq, Lean.FromJson

/-- Each account belongs to one customer. A customer can own any number of accounts. -/
@[relationship .manyToOne]
def ownership (account : Account) (customer : Customer) : Prop := account.owner = customer.name

instance (a : Account) (c : Customer) : Decidable (ownership a c) :=
  inferInstanceAs (Decidable (a.owner = c.name))

@[entity transactionNumber]
structure Transaction where
  transactionNumber : Nat
  source : AccountNumber
  destination : AccountNumber
  amount : EuroCents
  reference : Nat
deriving Repr, DecidableEq, Lean.FromJson

/-- Each transaction debits one source account. -/
@[relationship .manyToOne]
def debit (transaction : Transaction) (account : Account) : Prop :=
  transaction.source = account.accountNumber

/-- Each transaction credits one destination account. -/
@[relationship .manyToOne]
def credit (transaction : Transaction) (account : Account) : Prop :=
  transaction.destination = account.accountNumber

instance (t : Transaction) (a : Account) : Decidable (debit t a) :=
  inferInstanceAs (Decidable (t.source = a.accountNumber))

instance (t : Transaction) (a : Account) : Decidable (credit t a) :=
  inferInstanceAs (Decidable (t.destination = a.accountNumber))

@[lifecycle Account.status]
def accountLife : Reglur.Lifecycle Status where
  initial := .active
  transitions := [(.active, .hold), (.hold, .active), (.active, .closed)]
  terminal := [.closed]

example : accountLife.ValidHistory [.active, .hold, .active, .closed] := by decide
example : ¬ accountLife.ValidHistory [.active, .hold, .closed] := by decide

inductive Response where
  | ready
  | transferred
  | closed
  | referenceConflict
  | unknownAccount
  | sameAccount
  | zeroAmount
  | accountClosed
  | insufficientFunds
  | balanceRemaining
  | holdPlaced
  | holdReleased
  | accountOnHold
  | notOnHold
deriving Repr, DecidableEq, Lean.FromJson

@[entity reference]
structure Receipt where
  reference : Nat
  source : AccountNumber
  destination : AccountNumber
  amount : EuroCents
  response : Response
deriving Repr, DecidableEq, Lean.FromJson

/-- A receipt names the requested source account, which may be unknown. -/
@[relationship (per receipt := .atMost 1) (per account := .any)]
def source (receipt : Receipt) (account : Account) : Prop := receipt.source = account.accountNumber

/-- The requested destination may also be unknown. -/
@[relationship (per receipt := .atMost 1) (per account := .any)]
def destination (receipt : Receipt) (account : Account) : Prop :=
  receipt.destination = account.accountNumber

/-- Each transaction matches one receipt by payment reference. A refusal has no transaction. -/
@[relationship (per transaction := .exactly 1) (per receipt := .atMost 1)]
def payment (transaction : Transaction) (receipt : Receipt) : Prop :=
  transaction.reference = receipt.reference

instance (r : Receipt) (a : Account) : Decidable (source r a) :=
  inferInstanceAs (Decidable (r.source = a.accountNumber))

instance (r : Receipt) (a : Account) : Decidable (destination r a) :=
  inferInstanceAs (Decidable (r.destination = a.accountNumber))

instance (t : Transaction) (r : Receipt) : Decidable (payment t r) :=
  inferInstanceAs (Decidable (t.reference = r.reference))

@[domain]
structure Ledger where
  customers : List Customer := []
  accounts : List Account := []
  transactions : List Transaction := []
  receipts : List Receipt := []
deriving Repr, DecidableEq, Lean.FromJson

def Ledger.account (book : Ledger) (accountNumber : AccountNumber) : Option Account :=
  book.accounts.find? (·.accountNumber == accountNumber)

def Ledger.total (book : Ledger) : EuroCents := (book.accounts.map (·.balance)).sum

def Ledger.receipt (book : Ledger) (reference : Nat) : Option Receipt :=
  book.receipts.find? (·.reference == reference)

abbrev Effect := Reglur.Effect Ledger Response

namespace Accounts
chapter "Account status" where
  description := "A hold is temporary. Closing an account is permanent."

@[action "place a hold on account {accountNumber}"]
structure PlaceHold where
  accountNumber : AccountNumber

@[action "release the hold on account {accountNumber}"]
structure ReleaseHold where
  accountNumber : AccountNumber

@[action "close account {accountNumber}"]
structure CloseAccount where
  accountNumber : AccountNumber

end Accounts

namespace Transfers
chapter "Transfers" where
  description := "Use a new reference for each payment. To retry a payment, use its original reference."

@[action "transfer {amount} cents from {source} to {destination} with reference {reference}"]
structure Transfer where
  source : AccountNumber
  destination : AccountNumber
  amount : EuroCents
  reference : Nat

end Transfers
end Banking
