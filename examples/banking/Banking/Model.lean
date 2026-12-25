import Banking.Rules

namespace Banking

abbrev Outcome := Reglur.Outcome Ledger Response Reglur.Silent

def answer (book : Ledger) (response : Response) : Outcome := {
  model := book
  returned := response
  announced := []
}

@[fixture "account {accountNumber} for {owner} with {balance} cents"]
def Ledger.givenAccount
    (book : Ledger) (accountNumber : AccountNumber) (owner : String) (balance : EuroCents)
    : Outcome :=
  let customer : Customer := ⟨owner⟩
  let customers :=
    if customer ∈ book.customers then book.customers else book.customers ++ [customer]
  let account : Account := { accountNumber, owner, balance }
  answer { book with customers, accounts := book.accounts ++ [account] } .ready

def Accounts.Request.outcome (request : Accounts.Request) : Outcome :=
  answer request.result request.response

@[handler]
def Ledger.place (book : Ledger) (request : Accounts.PlaceHold) : Outcome :=
  Accounts.Request.outcome ⟨request.accountNumber, .hold, book⟩

@[handler]
def Ledger.release (book : Ledger) (request : Accounts.ReleaseHold) : Outcome :=
  Accounts.Request.outcome ⟨request.accountNumber, .active, book⟩

@[handler]
def Ledger.close (book : Ledger) (request : Accounts.CloseAccount) : Outcome :=
  Accounts.Request.outcome ⟨request.accountNumber, .closed, book⟩

/-- Change the balance of the named account in place. -/
def adjust (accountNumber : AccountNumber) (change : EuroCents → EuroCents)
    : List Account → List Account
  | [] => []
  | a :: rest =>
    if a.accountNumber = accountNumber then
      { a with balance := change a.balance } :: rest
    else
      a :: adjust accountNumber change rest

def Ledger.firstTransfer (book : Ledger) (request : Transfers.Transfer) : Outcome :=
  match Transfers.Request.refusal ⟨request, book⟩ with
  | some reason => answer book reason
  | none =>
    let debited := adjust request.source (· - request.amount) book.accounts
    let credited := adjust request.destination (· + request.amount) debited
    let transaction : Transaction := ⟨
      book.transactions.length + 1,
      request.source,
      request.destination,
      request.amount,
      request.reference
    ⟩
    answer { book with accounts := credited, transactions := book.transactions ++ [transaction] }
      .transferred

@[handler]
def Ledger.send (book : Ledger) (request : Transfers.Transfer) : Outcome :=
  match book.receipt request.reference with
  | some original =>
    let response :=
      if request.source = original.source ∧ request.destination = original.destination
          ∧ request.amount = original.amount then
        original.response
      else
        .referenceConflict
    answer book response
  | none =>
    let result := book.firstTransfer request
    let receipt : Receipt :=
      ⟨request.reference, request.source, request.destination, request.amount, result.returned⟩
    answer { result.model with receipts := receipt :: book.receipts } result.returned

declare_actions

@[observer]
def ledger : Reglur.Observer Ledger Ledger where
  name := "ledger"
  sees := id

end Banking
