import Banking.Scenarios
import Banking.Proofs

namespace Banking

deriving instance Lean.FromJson for Action

def transferRequest (action : Action) (before : Ledger) : Option Transfers.Request :=
  match action with
  | .transfer source destination amount reference =>
    some { source, destination, amount, reference, before }
  | _ => none

def transferChecks :=
  Transfers.firstRules.onAction ledger fun action before => do
    let request ← transferRequest action before
    guard (before.receipt request.reference).isNone
    return request

def retryChecks :=
  Transfers.retryRules.onAction ledger fun action before => do
    let request ← transferRequest action before
    return ⟨request, ← before.receipt request.reference⟩

def statusChecks :=
  Accounts.rules.onAction ledger fun (action : Action) before =>
    match action with
    | .placeHold accountNumber => some ⟨accountNumber, .hold, before⟩
    | .releaseHold accountNumber => some ⟨accountNumber, .active, before⟩
    | .closeAccount accountNumber => some ⟨accountNumber, .closed, before⟩
    | _ => none

private def euros (cents : EuroCents) : String := s!"€{cents / 100}.{cents / 10 % 10}{cents % 10}"

declare_rulebook "Bank transfers" where
  diagramNotes := [``payment]
  pickAction := pickTransfer
  randomScenarios := 100
  shortest := 12
  sourceLink := fun s => Reglur.generatorRevision.map fun rev => s.github "redoz/reglur" rev "examples/banking"
  fieldFormats := [(``Account.balance, euros), (``Transaction.amount, euros), (``Receipt.amount, euros)]
  laws := domain_laws% ledger [ownership, debit, credit, source, destination, payment, accountLife] ++
    laws_for% ledger [conservesMoney, closedAccountsAreEmpty, receiptMatchesPayment] ++
    transferChecks ++ retryChecks ++ statusChecks

#eval rulebook.check
#guard rulebook.rulesBreakLaws.isEmpty

/--
Once setup is complete, no sequence of business actions can change
the total, starting from any ledger.
-/
theorem conservation
    (start : Ledger)
    (actions : List Action) (business : ∀ a ∈ actions, rulebook.isFixture a = false)
    : conservesMoney start (Reglur.after perform start actions) := by
  induction actions generalizing start with
  | nil => rfl
  | cons a rest ih =>
    have step : conservesMoney start (perform start a).model := by
      have ordinary := business a (by simp)
      cases a with
      | transfer source destination amount reference =>
        exact transfer_conserves_money start ⟨source, destination, amount, reference⟩
      | placeHold accountNumber =>
        exact status_change_conserves_money ⟨accountNumber, .hold, start⟩
      | releaseHold accountNumber =>
        exact status_change_conserves_money ⟨accountNumber, .active, start⟩
      | closeAccount accountNumber =>
        exact status_change_conserves_money ⟨accountNumber, .closed, start⟩
      | givenAccount =>
        change true = false at ordinary
        contradiction
    have remaining := ih (perform start a).model (fun b h => business b (List.mem_cons_of_mem _ h))
    exact Eq.trans remaining step

end Banking
