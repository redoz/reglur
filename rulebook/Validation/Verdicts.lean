import Courses.Domain

namespace Validation

/--
Independent questions about one course register, including deliberately
invalid snapshots that the order handlers would never produce.
-/
structure Verdicts where
  keysOnly : Bool
  unrestricted : Bool
  everySeatHasAnOrder : Bool
  oneToTwenty : Bool
  ordersReversed : Bool
  seatsReversed : Bool
  pricesChanged : Bool
  violations : List String
deriving Repr, DecidableEq, Lean.ToJson, Lean.FromJson

end Validation
