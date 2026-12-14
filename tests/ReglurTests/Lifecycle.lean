import Reglur
import ReglurTests.Support

namespace Orders

inductive Status where
  | draft | submitted | approved | shipped | delivered | cancelled
deriving DecidableEq

@[entity number]
structure Order where
  number : Nat
  status : Status

@[lifecycle Order.status]
def fulfilment : Reglur.Lifecycle Status where
  initial := .draft
  terminal := [.delivered, .cancelled]
  transitions := [
    (.draft, .submitted),
    (.submitted, .approved),
    (.approved, .shipped),
    (.shipped, .delivered),
    (.draft, .cancelled),
    (.submitted, .cancelled),
    (.approved, .cancelled)
  ]

example : fulfilment.Allows .approved .cancelled := by decide
example : ¬fulfilment.Allows .shipped .cancelled := by decide
example : fulfilment.ValidHistory [.draft, .submitted, .approved, .shipped, .delivered] := by decide
example : fulfilment.ValidHistory [.draft, .cancelled, .cancelled] := by decide
example : ¬fulfilment.ValidHistory [.draft, .cancelled, .draft] := by decide
example : ¬fulfilment.ValidHistory [.submitted, .approved] := by decide
example : ¬fulfilment.ValidHistory [] := by decide

#fails_with "unreachable"
  @[lifecycle Order.status]
  def disconnected : Reglur.Lifecycle Status :=
    { fulfilment with initial := .submitted }
#end

#fails_with "terminal state"
  @[lifecycle Order.status]
  def premature : Reglur.Lifecycle Status :=
    { fulfilment with terminal := [.approved, .delivered, .cancelled] }
#end

#fails_with "outgoing transition"
  @[lifecycle Order.status]
  def deadEnd : Reglur.Lifecycle Status :=
    { fulfilment with terminal := [.cancelled] }
#end

#fails_with "must have type"
  @[lifecycle Order.number]
  def wrongField : Reglur.Lifecycle Status := fulfilment
#end

end Orders
