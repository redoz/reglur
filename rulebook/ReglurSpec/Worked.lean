import Exchange
import ReglurSpec.Protocol
import ReglurSpec.Language

namespace ReglurSpec.Authoring.Worked
open Lean

chapter "A complete example" where
  description := "A team orders seats on an online course. Follow the first two requests from the written scenario to the driver. Compare the number of seats with the prediction, then check whether the total ever decreased. The two questions can have different answers."

/--
In `Courses.Orders.twice` the team adds two seats and then three more.
The second request qualifies all five seats for the group rate. Expectations
check the price, the summary and the announcements without adding requests
to the script. `Exchange.exampleBook` selects this scenario and the
nondecreasing total law from the full course rulebook.
-/
@[rule "The compiled “Add twice” script must contain only the two additions. Both steps must be thorough."]
def script (title : String) (steps : List (Nat × Bool)) : Prop :=
  title = "Add twice" ∧ steps = [(2, true), (3, true)]

private def requests (steps : List (Reglur.Step Courses.Action)) :=
  steps.map fun step =>
    match step.actions with
    | [.add amount] => (amount, step.thorough)
    | _ => (0, false)

@[evidence "Recording the course order produces the required script."]
theorem recorded
    : script (Exchange.exampleBook.scripts.map (·.name)).head!
      (requests (Exchange.exampleBook.scripts.flatMap (·.steps))) := by
  unfold script
  decide +kernel

/--
The `add` action takes one natural number, `amount`. Use `order summary`
for sightings and `summary` in generated code. The other observers show the
orders and invitation history. Only the invitation history is slow.
-/
@[rule "The course vocabulary must specify the display name for sightings and the action name for requests."]
def vocabulary (file : Json) (names : String × String) : Prop :=
  let observer := fun (name display view : String) (slow : Bool) =>
    Json.mkObj [
      ("name", name), ("shownAs", display), ("slow", .bool slow),
      ("view", Json.mkObj [("ref", view)])
    ]
  ((file.getObjValD "actions").getArr?.toOption.bind (·[0]?)
      == some (Json.mkObj [
        ("name", names.1),
        ("inputs", toJson [Json.mkObj [("name", "amount"), ("type", "nat")]])
      ]))
    ∧ (file.getObjValD "observers"
      == toJson [
        observer "summary" names.2 "Summary" false,
        observer "orders" "orders" "Register" false,
        observer "invitations" "invitation history" "Invitations" true
      ])

run_meta do
  let some text := Exchange.exampleBook.vocabulary
    | throwError "expected course vocabulary"
  let .ok file := Json.parse text
    | throwError "invalid course vocabulary"
  let name := (``Courses.Action.add).getString!
  let names := (name, Courses.summary.name)
  letI : Decidable (stepName (``Courses.Orders.Add, true) name) := by
    unfold stepName; infer_instance
  letI : Decidable (vocabulary file names) := by unfold vocabulary; infer_instance
  unless decide (stepName (``Courses.Orders.Add, true) name) && decide (vocabulary file names) do
    throwError "course declaration, generated case and vocabulary disagree"

/--
In the first step, the system under test returns 2, announces added and displays 2. In the second step, the expected response is 5. The display must also show 5. If the actual response and display both give 4, the run command fails. The total still increases from 2 to 4, so the laws command passes.
-/
@[rule "Reglur must check the expected total and the transition law separately."]
def verdicts (lastTotal : Nat) (passes : Bool × Bool) : Prop :=
  passes.1 = decide (lastTotal = 5) ∧ passes.2 = decide (2 ≤ lastTotal)

private def check (lastTotal : Nat) : Bool := Id.run do
  let .ok (matchesModel, keepsLaw) := Exchange.observeTotals lastTotal
    | return false
  letI : Decidable (verdicts lastTotal (matchesModel, keepsLaw)) := by
    unfold verdicts; infer_instance
  return decide (verdicts lastTotal (matchesModel, keepsLaw))

#guard [0, 1, 2, 4, 5, 6].all check

-- A model-only law sees the whole group. A failing case with only
-- the last addition's response confirms that Reglur ran the law.
private def grouped (responses : List Courses.Response) : Bool :=
  let expected : Behaviour.OutsideStep := ⟨
    [toJson (Courses.Action.add 2), toJson (Courses.Action.add 3)],
    responses.map toJson,
    toJson ["added", "added", "groupRateApplied"],
    Exchange.views 0 0,
    Exchange.views 5 5
  ⟩
  let law :=
    Reglur.Law.ofCheck "Observe the whole group" fun seen =>
      .ok (some (decide (Behaviour.outside expected seen)))
  let group : Courses.Scenario Unit :=
    Reglur.Scenario.together do
      Courses.add 2
      Courses.add 3
  let book := { Exchange.exampleBook with scenarios := [("Add together", group)], laws := [law] }
  !book.scripts.isEmpty && book.rulesBreakLaws.isEmpty

#guard grouped [.added 2 false, .added 5 true] && ! grouped [.added 5 true]

@[rule "The runner and driver must alternate lines in the specified order until stop."]
def exchange (amounts : List Nat) (returned : List Nat) : Prop :=
  amounts = [2, 3] ∧ returned = [2, 5]

run_meta do
  let book := Exchange.exampleBook
  let [s] := book.scripts
    | throwError "expected one course script"
  let hello := fun fp =>
    Json.mkObj [("hello", Json.mkObj [("protocol", toJson (2 : Nat)), ("fingerprint", fp)])]
  let mut lines := [
    hello (toJson book.fingerprint), hello .null,
    Reglur.withBudget
      (toJson (Reglur.Request.start s.name "sample-001" : Reglur.Request Courses.Action)) 60000,
    Json.str "started"
  ]
  let mut model := book.start
  let mut totals := []
  for step in s.steps do
    let (request, response, _, next) := book.foresee { model, names := [] } step [0]
    let .ok (Courses.Response.added total _) := fromJson? response
      | throwError "expected added seats"
    lines := lines ++ [Reglur.withBudget request 60000, Exchange.reply totals.isEmpty total]
    totals := totals ++ [total]
    model := next
  let amounts := (requests s.steps).map Prod.fst
  letI : Decidable (exchange amounts totals) := by unfold exchange; infer_instance
  unless decide (exchange amounts totals) do
    throwError "unexpected course exchange"
  addDocStringCore ``exchange
    ("The example uses a fixed run identifier and a full step budget. The driver reports an \
        unknown fingerprint. Each line is a separate message.\
        \n\
        \n```json\n"
      ++ String.intercalate "\n" ((lines ++ [Json.str "stop"]).map Json.compress) ++ "\n```")

end ReglurSpec.Authoring.Worked
