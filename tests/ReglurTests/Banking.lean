import Reglur

namespace Banking

@[value]
structure Money where
  pennies : Nat
deriving DecidableEq

@[entity id]
structure Customer where
  id : Nat
  name : String
deriving DecidableEq

@[entity number]
structure Account where
  number : Nat
  owner : Nat
  balance : Money
deriving DecidableEq

@[relationship .manyToOne]
def ownership (account : Account) (customer : Customer) : Prop :=
  account.owner = customer.id

@[domain]
structure Bank where
  customers : List Customer
  accounts : List Account

end Banking
