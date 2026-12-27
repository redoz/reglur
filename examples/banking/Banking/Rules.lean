import Banking.Domain

namespace Banking

@[transition "Money is neither created nor lost"]
def conservesMoney (before after : Ledger) : Prop :=
  requirement% before after "The total must stay the same."

@[invariant "Closed accounts hold no money"]
def closedAccountsAreEmpty (book : Ledger) : Prop :=
  requirement% book "For each account with status Closed, the balance must be 0."

@[invariant "A receipt has a matching transaction exactly when the payment succeeded"]
def receiptMatchesPayment (book : Ledger) : Prop :=
  ∀ receipt ∈ book.receipts,
    (receipt.response = .transferred ↔ ∃ t ∈ book.transactions, payment t receipt)
      ∧ ∀ t ∈ book.transactions,
        payment t receipt
          → t.source = receipt.source ∧ t.destination = receipt.destination
            ∧ t.amount = receipt.amount

namespace Transfers

structure Request extends Transfer where
  before : Ledger

/--
Report the first applicable reason. In particular a closed account
does not disclose whether it could have funded the transfer.
-/
def Request.refusal (request : Request) : Option Response :=
  match request.before.account request.source, request.before.account request.destination with
  | some payer, some recipient =>
    if request.source = request.destination then
      some .sameAccount
    else if request.amount = 0 then
      some .zeroAmount
    else if payer.status = .closed ∨ recipient.status = .closed then
      some .accountClosed
    else if payer.status = .hold then
      some .accountOnHold
    else if payer.balance < request.amount then
      some .insufficientFunds
    else
      none
  | _, _ => some .unknownAccount

section FirstTransfer
variable (request : Request) (effect : Effect)

/-- An account on hold can still receive money. -/
@[rule "For a new reference, send the money if every check passes. Otherwise give the first reason for refusal."]
def decision : Prop := effect.returned = request.refusal.getD .transferred

@[rule "A refusal leaves customers, accounts and transactions unchanged"]
def refusalIsHarmless : Prop :=
  effect.returned ≠ .transferred
    → effect.after.customers = request.before.customers
      ∧ effect.after.accounts = request.before.accounts
      ∧ effect.after.transactions = request.before.transactions

@[rule "Debit and credit exactly the requested amount once per new reference; leave all other balances alone"]
def exactAmount : Prop :=
  effect.returned = .transferred
    → ∀ a ∈ request.before.accounts, ∃ b ∈ effect.after.accounts,
      a.accountNumber = b.accountNumber
        ∧ (if a.accountNumber = request.source then
             b.balance + request.amount = a.balance
           else if a.accountNumber = request.destination then
             b.balance = a.balance + request.amount
           else
             b.balance = a.balance)

@[rule "A transfer cannot change the customers, account identities, owners or statuses"]
def sameAccounts : Prop :=
  effect.after.customers = request.before.customers
    ∧ effect.after.accounts.map (fun a => (a.accountNumber, a.owner, a.status))
      = request.before.accounts.map (fun a => (a.accountNumber, a.owner, a.status))

@[rule "Record each successful transfer as one transaction, only on the first request"]
def recordTransfer : Prop :=
  effect.returned = .transferred
    → effect.after.transactions
      = request.before.transactions ++ [{
        transactionNumber := request.before.transactions.length + 1
        source := request.source
        destination := request.destination
        amount := request.amount
        reference := request.reference
      }]

@[rule "Keep the first response for each reference, including refusals"]
def issueReceipt : Prop :=
  effect.after.receipts
    = ⟨request.reference, request.source, request.destination, request.amount, effect.returned⟩
      :: request.before.receipts

end FirstTransfer

def firstRules :=
  rules_for% [decision, refusalIsHarmless, exactAmount, sameAccounts, recordTransfer, issueReceipt]

structure Retry extends Request where
  original : Receipt

/-- Changing the source, destination or amount causes a reference conflict. -/
@[rule "Return the original response on a retry. Never change the ledger for a used reference."]
def replay (request : Retry) (effect : Effect) : Prop :=
  effect.after = request.before
    ∧ effect.returned
      = if request.source = request.original.source
            ∧ request.destination = request.original.destination
            ∧ request.amount = request.original.amount then
          request.original.response
        else
          .referenceConflict

def retryRules := rules_for% [replay]

@[decision "Retry a transfer with a used reference"]
def retry : Reglur.Decision retryRules := by derive_decision

end Transfers

namespace Accounts

structure Request where
  accountNumber : AccountNumber
  target : Status
  before : Ledger

variable (request : Request) (effect : Effect)

def Request.response : Response :=
  match request.before.account request.accountNumber with
  | none => .unknownAccount
  | some a =>
    match a.status, request.target with
    | .closed, _ => .accountClosed
    | .hold, .active => .holdReleased
    | .hold, _ => .accountOnHold
    | .active, .hold => .holdPlaced
    | .active, .active => .notOnHold
    | .active, .closed => if a.balance = 0 then .closed else .balanceRemaining

@[rule "Only active accounts can be put on hold. Release a hold to make the account active again."]
def holds : Prop := request.target ≠ .closed → effect.returned = request.response

@[rule "Close an active account with a zero balance. Refuse all other closure requests."]
def decision : Prop := request.target = .closed → effect.returned = request.response

def Request.accepted : Bool :=
  [Response.holdPlaced, .holdReleased, .closed].contains request.response

def Request.result : Ledger :=
  if request.accepted then {
    request.before with
    accounts :=
      request.before.accounts.map fun a =>
        if a.accountNumber = request.accountNumber then { a with status := request.target } else a
  }
  else
    request.before

@[rule "Change only the requested account’s status. A refusal changes nothing."]
def statusOnly : Prop := effect.after = request.result

def rules := rules_for% [holds, decision, statusOnly]

@[decision "Place or release a hold, or close an account"]
def changeStatus : Reglur.Decision rules := by derive_decision

end Accounts
end Banking
