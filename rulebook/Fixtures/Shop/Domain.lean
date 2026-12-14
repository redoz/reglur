import Lean.Data.Json

/-!
# What we ask Reglur to validate

Orders and order lines give us two kinds of entity and a relationship whose
ends have different bounds. A snapshot can describe mistakes too.
-/

namespace ShopFixture

open Lean

structure Line where
  id : Nat
  orderNumber : Nat
  price : Nat := 0
deriving Repr, DecidableEq, Inhabited, ToJson, FromJson

structure Snapshot where
  orders : List Nat
  lines : List Line
deriving Repr, DecidableEq, Inhabited, ToJson, FromJson

/-- Each answer is a separate question about the same snapshot. -/
structure Verdicts where
  keysOnly : Bool
  unrestricted : Bool
  everyLineHasAnOrder : Bool
  oneToTwenty : Bool
  ordersReversed : Bool
  linesReversed : Bool
  pricesChanged : Bool
  violations : List String
deriving Repr, DecidableEq, ToJson, FromJson

end ShopFixture
