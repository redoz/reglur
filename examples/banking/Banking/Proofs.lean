import Banking.Model

namespace Banking

theorem retry_exact
    (book : Ledger) (request : Transfers.Transfer)
    {original : Receipt} (used : book.receipt request.reference = some original)
    (out : Outcome)
    : Transfers.replay ⟨⟨request, book⟩, original⟩ ⟨out.returned, out.model⟩
      ↔ out = book.send request := by
  rw [Ledger.send, used]
  simpa [Transfers.retryRules, Reglur.Rules.permits, Transfers.replay] using
    Transfers.retry.silentExact ⟨⟨request, book⟩, original⟩ out

private theorem retry_unchanged
    (book : Ledger) (request : Transfers.Transfer)
    {original : Receipt} (used : book.receipt request.reference = some original)
    : (book.send request).model = book :=
  ((retry_exact book request used _).mpr rfl).1

private theorem other_account
    (accounts : List Account)
    (source destination : AccountNumber) (different : source ≠ destination)
    (change : EuroCents → EuroCents)
    : (adjust source change accounts).find? (·.accountNumber == destination)
      = accounts.find? (·.accountNumber == destination) := by
  induction accounts with
  | nil => rfl
  | cons a rest ih =>
    by_cases h : a.accountNumber = source
    · simp [adjust, h, different]
    · simp [adjust, h, List.find?_cons, ih]

private def sum (accounts : List Account) := (accounts.map (·.balance)).sum

private theorem change_in_total
    (accounts : List Account) (accountNumber : AccountNumber)
    (change : EuroCents → EuroCents)
    (a : Account) (found : accounts.find? (·.accountNumber == accountNumber) = some a)
    : sum (adjust accountNumber change accounts) + a.balance = sum accounts + change a.balance := by
  induction accounts with
  | nil => simp at found
  | cons first rest ih =>
    by_cases h : first.accountNumber = accountNumber
    · simp [h] at found
      subst a
      simp [sum, adjust, h, Nat.add_right_comm]
      exact Nat.add_comm _ _
    · simp [h] at found
      specialize ih found
      simpa [sum, adjust, h, Nat.add_assoc] using congrArg (first.balance + ·) ih

@[evidence "In the Lean model, a transfer preserves the total balance, whatever the response"]
theorem transfer_conserves_money (book : Ledger) (request : Transfers.Transfer)
    : conservesMoney book (book.send request).model := by
  cases used : book.receipt request.reference
  case some =>
    rw [retry_unchanged book request used]
    rfl
  rw [Ledger.send, used]
  change conservesMoney book (book.firstTransfer request).model
  unfold Ledger.firstTransfer
  split
  · rfl
  next allowed =>
    simp only [Transfers.Request.refusal] at allowed
    split at allowed
    next payer recipient sourceFound destinationFound =>
      by_cases same : request.source = request.destination
      · simp [same] at allowed
      rw [ite_eq_right same] at allowed
      repeat (split at allowed; · contradiction)
      rename_i short
      have enough := Nat.le_of_not_lt short
      unfold Ledger.account at sourceFound destinationFound
      have debit := change_in_total _ _ (· - request.amount) _ sourceFound
      have credit :=
        change_in_total (adjust request.source (· - request.amount) book.accounts)
          request.destination (· + request.amount) recipient
          (by rw [other_account _ _ _ same, destinationFound])
      rw [Nat.add_comm recipient.balance request.amount, ← Nat.add_assoc] at credit
      have credited := Nat.add_right_cancel credit
      simp only [conservesMoney, answer, Ledger.total, sum, EuroCents] at credited debit enough ⊢
      omega
    all_goals contradiction

theorem transfer_idempotent (book : Ledger) (request : Transfers.Transfer)
    : (book.send request).model.send request = book.send request := by
  cases h : book.receipt request.reference with
  | some original => rw [retry_unchanged book request h]
  | none =>
    have recorded
        : (book.send request).model.receipt request.reference
          = some ⟨
            request.reference,
            request.source,
            request.destination,
            request.amount,
            (book.send request).returned
          ⟩ := by
      rw [Ledger.send, h]
      simp [answer, Ledger.receipt]
    exact ((retry_exact _ request recorded _).mp (by simp [Transfers.replay])).symm

@[evidence "In the Lean model, refusing a transfer leaves customers, accounts and transactions unchanged"]
theorem refusal_preserves_finances (book : Ledger) (request : Transfers.Transfer)
    : let result := book.send request
      Transfers.refusalIsHarmless ⟨request, book⟩ ⟨result.returned, result.model⟩ := by
  cases used : book.receipt request.reference
  case some => simp [Transfers.refusalIsHarmless, retry_unchanged book request used]
  simp only [Transfers.refusalIsHarmless, Ledger.send, used]
  unfold Ledger.firstTransfer
  split <;> simp [answer]

theorem transaction_history (book : Ledger) (request : Transfers.Transfer)
    : (book.send request).model.transactions
      = if (book.receipt request.reference).isNone
            ∧ (book.send request).returned = .transferred then
          book.transactions ++ [⟨
            book.transactions.length + 1,
            request.source,
            request.destination,
            request.amount,
            request.reference
          ⟩]
        else
          book.transactions := by
  cases h : book.receipt request.reference
  case some => simp [retry_unchanged book request h]
  simp only [Ledger.send, h, Option.isNone_none, true_and, answer]
  unfold Ledger.firstTransfer
  split
  · next reason refused =>
      have h : reason ≠ .transferred := by
        intro eq
        subst reason
        simp only [Transfers.Request.refusal] at refused
        split at refused
        · repeat (split at refused; · contradiction)
          contradiction
        · contradiction
      simp [answer, h]
  · simp [answer]

theorem status_exact (request : Accounts.Request) (out : Outcome)
    : (Accounts.holds request ⟨out.returned, out.model⟩
        ∧ Accounts.decision request ⟨out.returned, out.model⟩
        ∧ Accounts.statusOnly request ⟨out.returned, out.model⟩)
      ↔ out = request.outcome := by
  by_cases closed : request.target = .closed <;> simpa [Accounts.rules, Reglur.Rules.permits,
      Accounts.holds, Accounts.decision, Accounts.statusOnly, Accounts.Request.outcome, closed]
    using Accounts.changeStatus.silentExact request out

private theorem status_ledger (request : Accounts.Request)
    : request.outcome.model = request.result :=
  ((status_exact request _).mpr rfl).2.2

theorem status_preserves_history (request : Accounts.Request)
    : request.outcome.model.transactions = request.before.transactions := by
  rw [status_ledger, Accounts.Request.result]
  split <;> rfl

@[evidence "In the Lean model, holding, releasing or closing an account preserves the total balance"]
theorem status_change_conserves_money (request : Accounts.Request)
    : conservesMoney request.before request.outcome.model := by
  rw [status_ledger, Accounts.Request.result]
  split
  · unfold conservesMoney
    simp only [Ledger.total, List.map_map]
    congr 2
    funext a
    simp only [Function.comp_apply]
    split <;> rfl
  · rfl

end Banking
