import Fixtures.Tally
import ReglurSpec.Protocol
import ReglurSpec.Language

namespace ReglurSpec.Authoring.Worked
open Lean

chapter "A complete example" where
  description := "Start with Tally: one action, one observer, one transition law and two requests. Expand the requirements to see the source, vocabulary and messages. Derive each output from the source. Then change the second actual response to distinguish a model disagreement from a law violation.\n\nFor larger books, use Rulebook composition and Domain validation to assemble declarations. From scenario to script defines recording. Talking to a driver defines the wire exchange. Generating a driver defines the native interfaces. Running a script and Combining rules determine verdicts. Exploring behaviour specifies generation and search. Using a rulebook and The reading edition and the driver specify what readers and tools receive."

@[rule "The compiled Tally script must contain only the two additions. Both steps must be thorough."]
def script (title : String) (steps : List (Nat × Bool)) : Prop :=
  title = "Add twice" ∧ steps = [(2,true), (3,true)]

run_meta do
  addDocStringCore ``script ("Compile this source with import Reglur. Use list to check the script. Use vocabulary to inspect the driver contract. Use laws to check the model. With a driver, compare run DRIVER and laws DRIVER using the same actual responses. Preserve the request order. The run identifier and remaining time depend on the execution.\n\n```lean\n" ++
    (include_str "../Fixtures/Tally.lean").trimAscii.toString ++
    "\n\ndef main (args : List String) : IO UInt32 := Tally.rulebook.main args\n```")

private def requests (steps : List (Reglur.Step Tally.Action)) :=
  steps.flatMap fun step => step.actions.map fun
    | .add amount => (amount,step.thorough)

@[evidence "Recording the compiled Tally scenario produces the required script."]
theorem recorded :
    script (Tally.rulebook.scripts.map (·.name)).head! (requests (Tally.rulebook.scripts.flatMap (·.steps))) := by
  unfold script
  decide

@[rule "The Tally vocabulary must specify the display name for sightings. It must specify the action name for requests."]
def vocabulary (file : Json) (names : String × String) : Prop :=
  (file.getObjValD "actions" == toJson [Json.mkObj [("name",names.1),
    ("inputs",toJson [Json.mkObj [("name","amount"),("type","nat")]])]]) ∧
  (file.getObjValD "observers" == toJson [Json.mkObj [("name","display"),("shownAs",names.2),
    ("slow",.bool false),("view",Json.mkObj [("ref","Reading")])]])

run_meta do
  let some text := Tally.rulebook.vocabulary | throwError "expected Tally vocabulary"
  let .ok file := Json.parse text | throwError "invalid Tally vocabulary"
  let name := (``Tally.Action.add).getString!
  let names := (name,Tally.display.name)
  letI : Decidable (stepName (``Tally.Add,true) name) := by unfold stepName; infer_instance
  letI : Decidable (vocabulary file names) := by unfold vocabulary; infer_instance
  unless decide (stepName (``Tally.Add,true) name) && decide (vocabulary file names) do
    throwError "Tally declaration, generated case and vocabulary disagree"
  addDocStringCore ``vocabulary ("Compare the generated JSON, including the fingerprint, with this complete file.\n\n```json\n" ++
    file.pretty ++ "\n```")

/-- In the first step, the system under test returns 2, announces added and displays 2. In the second step, the expected response is 5. The display must also show 5. If the actual response and display both give 4, the run command fails. The total still increases from 2 to 4, so the laws command passes. -/
@[rule "Reglur must check the expected total and the transition law separately."]
def verdicts (lastTotal : Nat) (passes : Bool × Bool) : Prop :=
  passes.1 = decide (lastTotal = 5) ∧ passes.2 = decide (2 ≤ lastTotal)

private def reply (total : Nat) : Json :=
  Json.mkObj [("performed", Json.mkObj [("returned",toJson total), ("announced",toJson ["added"]),
    ("sightings", .arr #[Json.mkObj [("observer","display"), ("view", Json.mkObj [("total",total)])]])])]

private def check (lastTotal : Nat) : Bool := Id.run do
  let book := Tally.rulebook
  let [s] := book.scripts | return false
  let mut model := book.start
  let mut matchesModel := true
  let mut keepsLaw := true
  for step in s.steps, total in [2,lastTotal] do
    let (_,expected,notices,next) := book.foresee {model, names := []} step [0]
    let views := book.observers.map fun o => (o.name, o.sees next)
    let actual := reply total
    let .ok (_,mismatch) := Reglur.checkAnswer [] expected notices views actual | return false
    matchesModel := matchesModel && mismatch.isNone
    let .ok report := Reglur.readReport ["display"] actual "performed" | return false
    let [law] := book.laws | return false
    let seen : Reglur.Seen := {
      action := none
      returned := report.returned
      announced := report.announced
      before := [("display",Json.mkObj [("total",toJson model.total)])]
      after := report.sightings }
    let .ok (some ok) := law.check seen | return false
    keepsLaw := keepsLaw && ok
    model := next
  letI : Decidable (verdicts lastTotal (matchesModel,keepsLaw)) := by unfold verdicts; infer_instance
  return decide (verdicts lastTotal (matchesModel,keepsLaw))

#guard [0,1,2,4,5,6].all check

-- A model-only law sees the whole group. A failing case with only
-- the last addition's response confirms that Reglur ran the law.
private def grouped (responses : List Nat) : Bool :=
  let total := fun n : Nat => [("display",Json.mkObj [("total",toJson n)])]
  let expected : Behaviour.OutsideStep := ⟨[toJson (Tally.Action.add 2), toJson (Tally.Action.add 3)],
    responses.map toJson, toJson ["added","added"], total 0, total 5⟩
  let law := Reglur.Law.ofCheck "Observe the whole group" fun seen =>
    .ok (some (decide (Behaviour.outside expected seen)))
  let group : Tally.Scenario Unit := Reglur.Scenario.together do
    Tally.add 2
    Tally.add 3
  let book := { Tally.rulebook with scenarios := [("Add together", group)], laws := [law] }
  !book.scripts.isEmpty && book.rulesBreakLaws.isEmpty

#guard grouped [2,5] && !grouped [5]

@[rule "The runner and driver must alternate lines in the specified order until stop."]
def exchange (amounts : List Nat) (returned : List Nat) : Prop :=
  amounts = [2,3] ∧ returned = [2,5]

run_meta do
  let book := Tally.rulebook
  let [s] := book.scripts | throwError "expected one Tally script"
  let hello := fun fp => Json.mkObj [("hello", Json.mkObj [("protocol",toJson (2 : Nat)),("fingerprint",fp)])]
  let mut lines := [hello (toJson book.fingerprint), hello .null,
    Reglur.withBudget (toJson (Reglur.Request.start s.name "sample-001" : Reglur.Request Tally.Action)) 60000,
    Json.str "started"]
  let mut model := book.start
  let mut totals := []
  for step in s.steps do
    let (request,response,_,next) := book.foresee {model, names := []} step [0]
    let .ok total := response.getNat? | throwError "expected a numeric Tally response"
    totals := totals ++ [total]
    lines := lines ++ [Reglur.withBudget request 60000, reply total]
    model := next
  let amounts := (requests s.steps).map Prod.fst
  letI : Decidable (exchange amounts totals) := by unfold exchange; infer_instance
  unless decide (exchange amounts totals) do throwError "unexpected exchange for Tally"
  addDocStringCore ``exchange ("The example uses a fixed run identifier and a full step budget. The driver reports an unknown fingerprint. Each line is a separate message.\n\n```json\n" ++
    String.intercalate "\n" ((lines ++ [Json.str "stop"]).map Json.compress) ++ "\n```")

end ReglurSpec.Authoring.Worked
