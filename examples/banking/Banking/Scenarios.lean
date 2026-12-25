import Banking.Model

namespace Banking
open Reglur.Scenario

def jane := 101
def john := 202
def savings := 303

def twoAccounts : Scenario Unit := do
  givenAccount (accountNumber := jane) (owner := "Jane") (balance := 100)
  givenAccount (accountNumber := john) (owner := "John") (balance := 50)

namespace Transfers

@[scenario "Jane sends John €0.30; her savings are untouched",
  illustrates [decision, exactAmount, recordTransfer, conservesMoney]]
def payment : Scenario Unit := do
  twoAccounts
  givenAccount (accountNumber := savings) (owner := "Jane") (balance := 400)
  let result ← transfer (source := jane) (destination := john) (amount := 30) (reference := 1)
  expect result = .transferred
  let book ← see ledger
  expect (book.account jane).map (·.balance) = some 70
  expect (book.account john).map (·.balance) = some 80
  expect (book.account savings).map (·.balance) = some 400
  expect book.transactions = [⟨1, jane, john, 30, 1⟩]

@[scenario "Retrying a payment never pays twice, even after a hold", illustrates [replay]]
def retryPayment : Scenario Unit := do
  twoAccounts
  let paid ← transfer (source := jane) (destination := john) (amount := 30) (reference := 7)
  expect paid = .transferred
  let afterPayment ← see ledger
  let retry ← transfer (source := jane) (destination := john) (amount := 30) (reference := 7)
  expect retry = paid
  expect (← see ledger) = afterPayment
  placeHold jane
  let held ← see ledger
  let late ← transfer (source := jane) (destination := john) (amount := 30) (reference := 7)
  expect late = paid
  expect (← see ledger) = held

@[scenario "A used reference cannot pay a different amount or name a different account",
  illustrates [replay]]
def conflict : Scenario Unit := do
  twoAccounts
  transfer (source := jane) (destination := john) (amount := 10) (reference := 7)
  let before ← see ledger
  let changed ← transfer (source := jane) (destination := john) (amount := 20) (reference := 7)
  expect changed = .referenceConflict
  let payer ← transfer (source := john) (destination := john) (amount := 10) (reference := 7)
  expect payer = .referenceConflict
  let recipient ← transfer (source := jane) (destination := jane) (amount := 10) (reference := 7)
  expect recipient = .referenceConflict
  expect (← see ledger) = before

@[scenario "Two identical payments with distinct references have different transaction numbers. A refusal adds no transaction.",
  illustrates [recordTransfer, refusalIsHarmless]]
def transactionHistory : Scenario Unit := do
  twoAccounts
  transfer (source := jane) (destination := john) (amount := 50) (reference := 1)
  let refused ← transfer (source := jane) (destination := john) (amount := 51) (reference := 2)
  expect refused = .insufficientFunds
  expect (← see ledger).transactions = [⟨1, jane, john, 50, 1⟩]
  transfer (source := jane) (destination := john) (amount := 50) (reference := 3)
  let closure ← closeAccount jane
  expect closure = .closed
  expect (← see ledger).transactions = [⟨1, jane, john, 50, 1⟩, ⟨2, jane, john, 50, 3⟩]

@[scenario "With €1.00 available, €1.01 is refused and the full €1.00 is still available",
  illustrates [decision, refusalIsHarmless]]
def boundary : Scenario Unit := do
  twoAccounts
  let before ← see ledger
  let refused ← transfer (source := jane) (destination := john) (amount := 101) (reference := 1)
  expect refused = .insufficientFunds
  expect (← see ledger).accounts = before.accounts
  let paid ← transfer (source := jane) (destination := john) (amount := 100) (reference := 2)
  expect paid = .transferred
  let back ← transfer (source := john) (destination := jane) (amount := 150) (reference := 3)
  expect back = .transferred

@[scenario "A transfer needs two distinct existing accounts and a positive amount",
  illustrates [decision]]
def invalidRequests : Scenario Unit := do
  twoAccounts
  let missing ← transfer (source := jane) (destination := 999) (amount := 1) (reference := 1)
  expect missing = .unknownAccount
  let unknown ← transfer (source := 999) (destination := john) (amount := 1) (reference := 2)
  expect unknown = .unknownAccount
  let same ← transfer (source := jane) (destination := jane) (amount := 0) (reference := 3)
  expect same = .sameAccount
  let zero ← transfer (source := jane) (destination := john) (amount := 0) (reference := 4)
  expect zero = .zeroAmount

@[scenario "Closed takes precedence over insufficient funds, and a closed account cannot receive money",
  illustrates [decision, closedAccountsAreEmpty]]
def closedAtEitherEnd : Scenario Unit := do
  givenAccount (accountNumber := jane) (owner := "Jane") (balance := 0)
  givenAccount (accountNumber := john) (owner := "John") (balance := 50)
  let result ← closeAccount jane
  expect result = .closed
  let outgoing ← transfer (source := jane) (destination := john) (amount := 1) (reference := 1)
  expect outgoing = .accountClosed
  let incoming ← transfer (source := john) (destination := jane) (amount := 1) (reference := 2)
  expect incoming = .accountClosed

end Transfers

namespace Accounts

@[scenario "Jane can receive €0.20 on hold, but can only spend it after release",
  illustrates [holds, Transfers.decision]]
def incomingDuringHold : Scenario Unit := do
  twoAccounts
  let placed ← placeHold jane
  expect placed = .holdPlaced
  let incoming ← transfer (source := john) (destination := jane) (amount := 20) (reference := 1)
  expect incoming = .transferred
  let before ← see ledger
  expect (before.account jane).map (·.balance) = some 120
  let blocked ← transfer (source := jane) (destination := john) (amount := 120) (reference := 2)
  expect blocked = .accountOnHold
  expect (← see ledger).accounts = before.accounts
  let released ← releaseHold jane
  expect released = .holdReleased
  let retry ← transfer (source := jane) (destination := john) (amount := 120) (reference := 2)
  expect retry = .accountOnHold
  let sent ← transfer (source := jane) (destination := john) (amount := 120) (reference := 3)
  expect sent = .transferred

@[scenario "Even an empty account must be released before it can close",
  illustrates [holds, decision]]
def releaseBeforeClosing : Scenario Unit := do
  givenAccount (accountNumber := jane) (owner := "Jane") (balance := 0)
  let early ← releaseHold jane
  expect early = .notOnHold
  placeHold jane
  let repeated ← placeHold jane
  expect repeated = .accountOnHold
  let blocked ← closeAccount jane
  expect blocked = .accountOnHold
  releaseHold jane
  let result ← closeAccount jane
  expect result = .closed
  let late ← placeHold jane
  expect late = .accountClosed
  let reopen ← releaseHold jane
  expect reopen = .accountClosed

@[scenario "An account can be closed once its last cent has gone",
  illustrates [decision, closedAccountsAreEmpty]]
def emptyFirst : Scenario Unit := do
  twoAccounts
  let refused ← closeAccount jane
  expect refused = .balanceRemaining
  transfer (source := jane) (destination := john) (amount := 100) (reference := 1)
  let result ← closeAccount jane
  expect result = .closed
  let again ← closeAccount jane
  expect again = .accountClosed
  let missing ← closeAccount 999
  expect missing = .unknownAccount

end Accounts

namespace Transfers

@[scenario "Four payments of €2.01 each move €8.04 and leave four transactions",
  illustrates [exactAmount, recordTransfer, conservesMoney]]
def fourPayments : Scenario Unit := do
  givenAccount (accountNumber := jane) (owner := "Jane") (balance := 1000)
  givenAccount (accountNumber := john) (owner := "John") (balance := 0)
  for reference in [1, 2, 3, 4] do
    let response ←
      transfer (source := jane) (destination := john) (amount := 201) (reference := reference)
    expect response = .transferred
  let book ← see ledger
  expect (book.account jane).map (·.balance) = some 196
  expect (book.account john).map (·.balance) = some 804
  expect book.transactions.map (·.transactionNumber) = [1, 2, 3, 4]

end Transfers

open Reglur (Gen)

def pickTransfer (book : Ledger) : Gen Action := do
  if book.accounts.isEmpty then return .givenAccount jane "Jane" 5000
  if book.accounts.length == 1 then return .givenAccount john "John" 5000
  let (payer, recipient) := if ← Gen.chance 50 then (jane, john) else (john, jane)
  let amount ← Gen.oneOf [1, 199, 200, 201, 202, 500, ← Gen.below 1001]
  let fresh := book.receipts.length + 1
  let reference := if ← Gen.chance 15 then 1 else fresh
  return .transfer payer recipient amount reference

end Banking
