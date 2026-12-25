import Reglur
import ReglurTests.Support
import ReglurTests.Imports.Requirements
import ReglurTests.Imports.Proof

namespace ReglurTests.Other
chapter "Another book"
end ReglurTests.Other

namespace ReglurTests.Book

namespace Payments.Internal.Transfers
chapter "Transfers"
end Payments.Internal.Transfers

namespace Payments
chapter "Payments" where
  description := "Moving money."

#fails_with "already declared"
  chapter "A second title"
#end

end Payments

namespace Accounts
chapter "Accounts"

@[entity number]
structure Account where
  number : Nat

@[invariant "The account number is nonnegative"]
def numbered (account : Account) : Prop := 0 ≤ account.number
end Accounts

namespace Payments
@[evidence "Natural numbers are nonnegative"]
theorem numbers (account : Accounts.Account) : Accounts.numbered account := Nat.zero_le _
end Payments

namespace Payments.Internal.Transfers
@[value]
structure Receipt where
  recipient : Accounts.Account
end Payments.Internal.Transfers

structure Model where
deriving DecidableEq

@[action]
def Model.reset (m : Model) : Reglur.Outcome Model Bool Reglur.Silent := {
  model := m
  returned := true
  announced := []
}

declare_actions
declare_rulebook "Bank"

#guard rulebook.chapters.length == 3
#guard rulebook.ownerOf `ReglurTests.Book.Payments.Internal.helper
  == some `ReglurTests.Book.Payments
#guard rulebook.ownerOf ``Model.reset == none
#guard rulebook.chapters.any fun c =>
  c.title == "Transfers" && c.parent == some `ReglurTests.Book.Payments
    && c.references == [`ReglurTests.Book.Accounts]
#guard rulebook.chapters.any fun c =>
  c.title == "Payments" && c.description == "Moving money." && c.parent.isNone
    && c.references.isEmpty

end ReglurTests.Book

namespace ReglurTests.Imports

#fails_with "conflicting requirement annotations for `ReglurTests.disputed`"
  def duplicate := rules_for% [disputed]
#end

-- Only the selected declarations matter. Both branches imported the same `paid`.
#guard (rules_for% [paid, charged]).permits 0 0

structure Model where
deriving DecidableEq

@[action]
def Model.pay (m : Model) (cents : Nat) : Reglur.Outcome Model Nat Reglur.Silent := ⟨cents, [], m⟩

declare_actions
declare_rulebook "Charges"

-- `charged` was unannotated in the module that registered the proof.
#guard Id.run do
  let .ok entries := (Lean.Json.parse rulebook.catalog).bind Lean.Json.getArr?
    | return false
  let some proof := entries.find? (·.getObjValD "kind" == .str "proof")
    | return false
  return proof.getObjValD "targets" == Lean.toJson ([``paid, ``charged, ``paid].map (·.toString))

end ReglurTests.Imports
