import Reglur
import ReglurTests.Support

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
end Accounts

namespace Payments.Internal.Transfers
@[value]
structure Receipt where
  recipient : Accounts.Account
end Payments.Internal.Transfers

structure Model where
deriving DecidableEq

@[action]
def Model.reset (m : Model) : Reglur.Outcome Model Bool Reglur.Silent :=
  { model := m, returned := true, announced := [] }

declare_actions
declare_rulebook "Bank"

#guard rulebook.chapters.length == 3
#guard rulebook.ownerOf `ReglurTests.Book.Payments.Internal.helper ==
  some `ReglurTests.Book.Payments
#guard rulebook.ownerOf ``Model.reset == none
#guard rulebook.chapters.any fun c =>
  c.title == "Transfers" && c.parent == some `ReglurTests.Book.Payments &&
    c.references == [`ReglurTests.Book.Accounts]
#guard rulebook.chapters.any fun c =>
  c.title == "Payments" && c.description == "Moving money." && c.parent.isNone

end ReglurTests.Book
