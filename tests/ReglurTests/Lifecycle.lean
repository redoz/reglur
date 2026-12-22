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

-- Layout may change the reading direction, never the meaning or order of edges.
private def review : Reglur.Lifecycle Lean.Name where
  initial := `pending
  terminal := [`approved]
  transitions := [(`deferred, `pending), (`pending, `approved), (`pending, `deferred)]

#guard Id.run do
  let some layout := Reglur.Diagram.layered review | return false
  let [undo, approve, defer] := layout.routes | return false
  return !undo.forward && approve.forward && defer.forward &&
    undo.right.y != defer.right.y && layout.terminals.map (·.y) == [approve.right.y]

-- The standalone print image must have a single root.
#guard (Reglur.Diagram.lifecycleSvg review [{}, {}, {}]).any fun svg =>
  (svg.splitOn "</svg>").length == 2 && svg.endsWith "</svg>"

-- Prefer the table to a drawing that drops an edge between siblings.
#guard (Reglur.Diagram.layered { review with
  transitions := review.transitions ++ [(`deferred, `approved)] }).isNone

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
