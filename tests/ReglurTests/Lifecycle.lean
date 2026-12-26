import Reglur
import ReglurTests.Support

namespace Orders

inductive Status where
  | draft
  | submitted
  | approved
  | shipped
  | delivered
  | cancelled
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
example : ¬ fulfilment.Allows .shipped .cancelled := by decide
example : fulfilment.ValidHistory [.draft, .submitted, .approved, .shipped, .delivered] := by decide
example : fulfilment.ValidHistory [.draft, .cancelled, .cancelled] := by decide
example : ¬ fulfilment.ValidHistory [.draft, .cancelled, .draft] := by decide
example : ¬ fulfilment.ValidHistory [.submitted, .approved] := by decide
example : ¬ fulfilment.ValidHistory [] := by decide

@[rule "A submitted order must have status Submitted"]
def submission (_ : Unit) (status : Status) := status = .submitted

@[evidence "Submitting a draft is permitted"]
theorem submit : fulfilment.Allows .draft .submitted ∧ submission () .submitted := ⟨by decide, rfl⟩

@[evidence "An assumed approval does not prove a transition"]
theorem assumesApproval (_ : fulfilment.Allows .submitted .approved)
    : submission () .submitted ∧ ¬ fulfilment.Allows .draft .approved :=
  ⟨rfl, by decide⟩

run_meta do
  let catalog ← Reglur.Sugar.catalogFor `Orders [] #[] #[]
  let items := catalog.getArr?.toOption.getD #[]
  let some life := items.find? (·.getObjValD "id" == .str (``fulfilment).toString)
    | throwError "missing order lifecycle"
  let links := life.getObjValD "proofs"
  unless links == Lean.toJson [[``submit], [], [], [], [], [], []] do
    throwError "unexpected order transition proofs: {links}"
  let book := Reglur.Reader.Book.index (Lean.Json.mkObj [("catalog", catalog)])
  let fallback := (Reglur.Reader.lifecycle book life 1).render
  unless fallback.contains "Start: Draft" && fallback.contains "Approved → Shipped"
      && fallback.contains "href=\"#P01\"" do
    throwError "the undrawn lifecycle lost its states or proof"

-- Layout may change the reading direction, never the meaning or order of edges.
private def review : Reglur.Lifecycle Lean.Name where
  initial := `pending
  terminal := [`approved]
  transitions := [(`deferred, `pending), (`pending, `approved), (`pending, `deferred)]

#guard Id.run do
  let some layout := Reglur.Diagram.layered review
    | return false
  let [undo, approve, defer] := layout.routes
    | return false
  return !undo.forward && approve.forward && defer.forward && undo.right.y != defer.right.y
    && layout.terminals.map (·.y) == [approve.right.y]

-- The standalone print image must have a single root.
#guard (Reglur.Diagram.lifecycleSvg review [{}, {}, {}]).any fun svg =>
  (svg.splitOn "</svg>").length == 2 && svg.endsWith "</svg>"

-- A portrait tree must turn each state around the centre used to route its arrows.
#guard Id.run do
  let tree : Reglur.Lifecycle Lean.Name := {
    initial := `pending
    terminal := [`approved, `cancelled]
    transitions := [(`pending, `approved), (`pending, `cancelled)]
  }
  let some layout := Reglur.Diagram.layered tree
    | return false
  let some svg :=
      Reglur.Diagram.lifecycleSvg tree [{ caption := "Approve" }, { caption := "Cancel" }]
    | return false
  return svg.contains "class=\"tree\""
    && (svg.splitOn "class=\"edge-label\" x=\"0\" y=\"0\"").length == tree.transitions.length + 1
    && layout.states.all fun (_, centre) =>
      svg.contains s!"class=\"state\" transform-origin=\"{centre.x}px {centre.y}px\""

-- Prefer the table to a drawing that drops an edge between siblings.
#guard (Reglur.Diagram.layered {
  review with
  transitions := review.transitions ++ [(`deferred, `approved)]
}).isNone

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
