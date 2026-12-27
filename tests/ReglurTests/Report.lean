import ReglurTests.Fixtures
import ReglurTests.Chapters

namespace ReglurTests.Report

open Lean

private def entries (text : String) : Array Json :=
  ((Json.parse text).bind Json.getArr?).toOption.getD #[]

private def catalog := entries Fixtures.rulebook.catalog

#guard Id.run do
  let targets := toJson ["Order.accept", "Order.reject"]
  let correct := Json.mkObj [("id", "correct"), ("targets", targets)]
  let complete := Json.mkObj [("id", "complete"), ("targets", targets), ("exhaustive", true)]
  let links := Reglur.Reading.exhaustiveProofs #[correct, complete]
  return links #["Order.reject", "Order.accept"] == #["complete"]
    && (links #["Order.accept"]).isEmpty && (links #["Other.accept", "Order.reject"]).isEmpty
    && (links #["Order.accept", "Order.reject", "Order.defer"]).isEmpty

private def relation (source name target : String) : Json :=
  Json.mkObj
    [("kind", "relationship"), ("id", name), ("name", name), ("source", source), ("target", target)]

private def subject (id : String) : Json :=
  Json.mkObj [
    ("kind", "entity"), ("id", id), ("name", (id.splitOn ".").getLast!),
    ("fields", toJson [Json.mkObj [("name", "key"), ("type", "Nat")]])
  ]

#guard Id.run do
  let member := fun id => (subject id).setObjVal! "snapshots" (toJson ["Bookings"])
  let catalog := #[member "Booking", member "Calendar", relation "Booking" "uses" "Calendar"]
  let map := Reglur.Diagram.Concepts.overview catalog
  let .ok svg := map.getObjValAs? String "svg"
    | return false
  let group :=
    Json.mkObj [("title", "Bookings"), ("members", toJson ["Booking", "Calendar"]), ("above", true)]
  return svg.contains ">Bookings</text>" && map.getObjValD "groups" == toJson [group]
    && (svg.splitOn "class=\"card-heading\"").length == 3 && ! svg.contains "<line "
    && map == Reglur.Diagram.Concepts.overview catalog.reverse

#guard Id.run do
  let entities := #[
    (subject "One.Account").setObjVal! "description" "The original account.",
    (subject "Two.Account").setObjVal! "description" "A replacement keeps the balance."
  ]
  let data :=
    Json.mkObj
      [("catalog", toJson entities), ("conceptMap", Reglur.Diagram.Concepts.overview entities)]
  let render := fun book => (Reglur.Reader.domain (Reglur.Reader.Book.index book)).render
  let plain := render data
  let selected := render (data.setObjVal! "diagramNotes" (toJson ["Two.Account"]))
  return ! plain.contains "class=\"paper\""
    && plain.contains "data-tip=\"A replacement keeps the balance.\""
    && (selected.splitOn "class=\"paper\"").length == 2
    && selected.contains "data-tip=\"The original account.\""
    && selected.contains ">A replacement keeps the balance.</span>"

#guard Id.run do
  let book := { Fixtures.rulebook with diagramNotes := [`Missing.Account] }
  let .error problem := book.reportData
    | return false
  return problem.contains "diagramNotes" && problem.contains "Missing.Account"

#guard Id.run do
  let link :=
    (relation "Seat" "belongsTo" "Order").setObjVal! "perSource"
      (Json.mkObj [("min", 1), ("max", 1)])
  let link := link.setObjVal! "perTarget" (Json.mkObj [("min", 1), ("max", 20)])
  let items := #[subject "Order", subject "Seat", link]
  let data :=
    Json.mkObj [("catalog", toJson items), ("conceptMap", Reglur.Diagram.Concepts.overview items)]
  let html := (Reglur.Reader.domain (Reglur.Reader.Book.index data)).render
  return html.contains "data-end=\"source\" aria-label=\"Seat per Order: 1 to 20\">1 to 20</small>"
    && html.contains
      "data-end=\"target\" aria-label=\"Order per Seat: Exactly 1\">Exactly 1</small>"

#guard Id.run do
  let links := #[
    subject "Sale", subject "One.Account", subject "Two.Account",
    relation "Sale" "first" "One.Account", relation "Sale" "second" "One.Account",
    relation "One.Account" "a&b" "Two.Account"
  ]
  let map := Reglur.Diagram.Concepts.overview links
  let .ok svg := map.getObjValAs? String "svg"
    | return false
  let data := Json.mkObj [("conceptMap", map), ("catalog", toJson links)]
  let html := (Reglur.Reader.domain (Reglur.Reader.Book.index data)).render
  return map == Reglur.Diagram.Concepts.overview links.reverse && html.contains svg
    && html.contains "aria-label=" && ! html.contains "figcaption"
    && (html.splitOn "aria-controls=\"domain-fields\"").length == 2
    && html.contains "Show properties" && (html.splitOn "class=\"graph\"").length == 2
    && (html.splitOn "data-domain=\"One.Account\"").length == 2
    && (html.splitOn "data-domain=\"One.Account.key\"").length == 2
    && (html.splitOn "class=\"association\"").length == 4 && (svg.splitOn "data-link=").length == 4
    && svg.contains "a&amp;b" && svg.contains "One.Account" && svg.contains "Two.Account"

#guard Id.run do
  let catalog := #[
    subject "A", subject "B", subject "C", subject "D",
    relation "A" "starts" "C", relation "C" "ends" "D"
  ]
  let map := Reglur.Diagram.Concepts.overview catalog
  let column := fun id => ((map.getObjValD "positions").getObjValD id).getObjValD "column"
  return map.getObjValD "bands" == toJson [["A", "B"], ["starts"], ["C", "ends", "D"]]
    && column "C" == .str "left" && column "ends" == .str "across" && column "D" == .str "right"

#guard Id.run do
  let cycle := #[subject "Team", subject "Isolated", relation "Team" "manages" "Team"]
  let map := Reglur.Diagram.Concepts.overview cycle
  let data := Json.mkObj [("conceptMap", map), ("catalog", toJson cycle)]
  let html := (Reglur.Reader.domain (Reglur.Reader.Book.index data)).render
  let .ok svg := map.getObjValAs? String "svg"
    | return false
  return (Reglur.Diagram.Concepts.overview #[]).isNull && html.contains svg
    && svg.contains "data-from=\"1\" data-to=\"1\"" && (svg.splitOn ">Team<").length == 2
    && html.contains "data-domain=\"Isolated.key\"" && html.contains "data-domain=\"manages\""
    && (html.splitOn "data-domain=\"Team\"").length == 2

#guard Id.run do
  let pair := fun id => (subject id).setObjVal! "snapshots" (toJson ["Pair"])
  let cycle := #[
    pair "A", pair "B", subject "C",
    relation "A" "starts" "B", relation "B" "continues" "C", relation "C" "returns" "A"
  ]
  let map := Reglur.Diagram.Concepts.overview cycle
  let .ok svg := map.getObjValAs? String "svg"
    | return false
  let .ok rows := map.getObjValAs? (List (List String)) "bands"
    | return false
  return map == Reglur.Diagram.Concepts.overview cycle.reverse
    && rows.flatten.mergeSort == ["A", "B", "C", "continues", "returns", "starts"]
    && svg.contains "data-from=\"2\" data-to=\"0\"" && svg.contains ">Pair<"
    && (svg.splitOn "class=\"identity\"").length == 4

#guard Id.run do
  let ids := (List.range 32).map fun i => s!"Entity{i}"
  let catalog :=
    ((ids.map subject) ++ ids.map fun id => relation id s!"relates{id}" "Entity0").toArray
  let map := Reglur.Diagram.Concepts.overview catalog
  let .ok svg := map.getObjValAs? String "svg"
    | return false
  return (svg.splitOn "<svg ").length == 2
    && map == Reglur.Diagram.Concepts.overview catalog.reverse
    && (svg.splitOn "data-concept=").length == 33 && (svg.splitOn "data-link=").length == 33
    && (svg.splitOn "data-to=\"0\"").length == 33 && (svg.splitOn ">Entity0<").length == 2

private def requesters (fixed : Bool)
    : Option (Reglur.Participants Fixtures.Action Reglur.Silent) :=
  some {
    system := "Bank"
    notification := fun notice => nomatch notice
    requester := fun
      | .withdraw n =>
        some { role := if fixed then "Customer" else toString n, name := some (toString n) }
      | _ => none
  }

run_meta do
  for fixed in [true, false] do
    let participants := mkApp (mkConst ``requesters) (toExpr fixed)
    let renamed := catalog.map fun entry => entry.setObjVal! "title" "Display title"
    let .arr result ← Reglur.Sugar.attachRequesterRoles (.arr renamed) participants
      | failure
    let roles := result.filterMap (·.getObjValAs? String "requesterRole" |>.toOption)
    unless roles == (if fixed then #["Customer"] else #[]) do
      throwError "expected only a fixed role, got {roles}"

private def projection : Reglur.Reading.ObjectProjection where
  observer := "desk"
  relationship := "assignment"
  source := "Ticket"
  sourceId := "Desk.Ticket"
  sources := "tickets"
  sourceKey := "id"
  foreignKey := "agent"
  target := "Agent"
  targets := "agents"
  targetKey := "name"
  states := ["status"]

private def assignment (observer : String) (agents : List String) :=
  let ticket := Json.mkObj [("id", toJson 1), ("agent", "A&B"), ("status", "open")]
  let records := agents.map fun name => Json.mkObj [("name", toJson name)]
  let snapshot := Json.mkObj [("tickets", toJson [ticket]), ("agents", toJson records)]
  Reglur.Diagram.objectDiagram projection (Json.mkObj [("name", observer), ("after", snapshot)])

#guard (assignment "desk" ["A&B"]).any fun figure =>
  (figure.getObjValAs? String "svg").toOption.any (·.contains "A&amp;B")
#guard (assignment "desk" ["A&B", "A&B"]).isNone
#guard (assignment "desk" ["Other"]).isNone
#guard (assignment "other desk" ["A&B"]).isNone

-- A display format belongs to one projection. Integer keys stay exact
-- even when adjacent readings would round to the same floating-point value.
#guard Id.run do
  let low := 9007199254740992
  let row := fun n => Json.mkObj [("units", toJson (n : Nat))]
  let snapshot := fun n => Json.mkObj [("bins", toJson [row n])]
  let view := Json.mkObj [("before", snapshot low), ("after", snapshot (low + 1))]
  let step := Json.mkObj [("views", toJson [view])]
  let exampleData := Json.mkObj [("steps", toJson [step])]
  let entity := fun (id : String) =>
    Json.mkObj [
      ("kind", "entity"), ("id", id),
      ("fields", toJson [Json.mkObj [("name", "units")]])
    ]
  let [reading] :=
      Reglur.Reading.fieldReadings [(`Store.Bin.units, fun n => s!"{n} kg")]
        #[entity "Store.Bin", entity "Other.Bin"] [exampleData]
    | return false
  return reading.entity == "Store.Bin"
    && reading.values.getObjValD "9007199254740992" == .str "9007199254740992 kg"
    && reading.values.getObjValD "9007199254740993" == .str "9007199254740993 kg"

#guard Id.run do
  let entity := (subject "Seat").setObjVal! "key" "key"
  let life := Json.mkObj [("kind", "lifecycle"), ("entity", "Seat")]
  let book := Reglur.Reader.Book.index (Json.mkObj [("catalog", toJson [entity, life])])
  let seat := fun key => Json.mkObj [("key", toJson (key : Nat))]
  let view :=
    Json.mkObj [("name", "seats"), ("before", toJson [seat 2, seat 1]), ("after", toJson [seat 1])]
  let step := Json.mkObj [("views", toJson [view])]
  let #[first, second] := Reglur.Reader.columns book #[step]
    | return false
  return first.key == toJson 2 && second.key == toJson 1
    && (first.cell step false).render == "Removed" && (second.cell step false).render.isEmpty

-- A separate request type still leads to the checked handler, not a sampled withdrawal.
#guard catalog.any fun entry => Id.run do
  unless entry.getObjValD "handler" == .str (``Fixtures.Model.pay).toString do
    return false
  let graph := entry.getObjValD "activity"
  return graph.getObjValD "guard" == .str "Is the request amount greater than the model balance?"
    && (graph.getObjValD "yes").getObjValD "response" == .str "“Insufficient funds”"
    && (graph.getObjValD "no").getObjValD "response" == .str "“Paid”"

-- A positive question reverses the edges of a negative test, not the priority.
private def payInTens (model : Fixtures.Model) (amount : Nat) : Fixtures.Outcome :=
  if amount % 10 != 0 then
    ⟨.ready, [], model⟩
  else if amount > model.balance then
    ⟨.insufficientFunds, [], model⟩
  else
    ⟨.paid, [], model⟩

run_meta do
  let value := (← getConstInfo ``payInTens).value?.get!
  let some graph ← Reglur.Reading.actionActivity value
    | throwError "missing activity"
  let next := graph.getObjValD "yes"
  unless graph.getObjValD "guard" == .str "Is the amount a multiple of 10?"
      && (graph.getObjValD "no").getObjValD "response" == .str "“Ready”"
      && (next.getObjValD "yes").getObjValD "response" == .str "“Insufficient funds”"
      && (next.getObjValD "no").getObjValD "response" == .str "“Paid”" do
    throwError "incorrect activity edges: {graph}"

/--
info: Withdrawals cannot increase the balance

The balance must not increase.
-/
#guard_msgs in
#eval Reglur.preview ``Fixtures.neverIncreases

/-- error: `ReglurTests.Fixtures.Model.pay` is not a rule, invariant or transition -/
#guard_msgs in
#eval Reglur.preview ``Fixtures.Model.pay

-- These projections have the same spelling but different owners. The local
-- parameter must also retain its type outside its binder.
#guard catalog.any fun entry => Id.run do
  unless entry.getObjValD "id" == .str (``Fixtures.refuseOverdraft).toString do
    return false
  let .ok ranges := entry.getObjValAs? (Array Json) "hovers"
    | return false
  let .ok source := entry.getObjValAs? String "statement"
    | return false
  let mut fields := #[]
  let mut requests := 0
  for range in ranges do
    let .ok #[start, stop, .str name, .str type] := range.getArr?
      | return false
    let .ok a := start.getNat?
      | return false
    let .ok b := stop.getNat?
      | return false
    let term := ((source.take b).drop a).toString
    if term == "request" && type.endsWith "Withdrawal" then requests := requests + 1
    if term.endsWith ".balance" && type == "Nat" then fields := fields.push name
  return requests ≥ 3 && fields.contains (``Fixtures.Model.balance).toString
    && fields.contains (``Fixtures.Withdrawal.balance).toString

-- A local's printed type can be abbreviated. Its preview uses the resolved name.
#guard Id.run do
  let some item := catalog.find? (·.getObjValD "id" == .str (``Fixtures.refuseOverdraft).toString)
    | return false
  let view := item.getObjValD "sourceView"
  let .ok ranges := view.getObjValAs? (Array Json) "hovers"
    | return false
  let id := (``Fixtures.Withdrawal).toString
  let some preview := catalog.find? (·.getObjValD "id" == .str id)
    | return false
  let .ok code := preview.getObjValAs? String "preview"
    | return false
  return code.contains "structure Withdrawal extends Withdraw"
    && ranges.zipIdx.any fun (range, i) =>
      (range.getArrVal? 2).toOption == some (.str "")
        && (view.getObjValD "typeRefs").getObjValD (toString i) == .str id

-- The second binder shadows the first, but not in its own right-hand side.
-- The supplementary character makes byte, character and UTF-16 offsets differ.
def shadow (value : Nat) : String :=
  let value := "📖" ++ toString value
  value

run_cmd do
  Reglur.Sugar.saveSourceTerms
  let item := Json.mkObj [("id", (``shadow).toString), ("statement", "")]
  let #[entry] ←
      Elab.Command.liftTermElabM (Reglur.Sugar.attachSourceViews `ReglurTests.Report #[item])
    | throwError "expected one source window"
  let view := entry.getObjValD "sourceView"
  let .ok source := view.getObjValAs? String "statement"
    | throwError "missing local declaration"
  let .ok ranges := view.getObjValAs? (Array Json) "hovers"
    | throwError "missing type information"
  let parts := (source.splitOn "value").dropLast
  unless parts.length == 4 do
    throwError "expected two binders and two uses"
  let mut offset := 0
  for part in parts, type in ["Nat", "String", "Nat", "String"] do
    offset := offset + Lean.String.utf16Length part
    unless ranges.contains (.arr #[toJson offset, toJson (offset + 5), .str "", .str type]) do
      throwError "expected value : {type} at UTF-16 offset {offset}"
    offset := offset + 5

-- The same scenario also makes an affordable withdrawal. That is not an
-- illustration unless the author says so.
private def targets (kind : String) :=
  (catalog.filter fun entry => entry.getObjValD "kind" == .str kind).map (·.getObjValD "targets")
#guard targets "scenario" == #[toJson [(``Fixtures.refuseOverdraft).toString]]
#guard targets "proof"
  == #[
    toJson [(``Fixtures.refuseOverdraft).toString, (``Fixtures.payWithdrawal).toString],
    toJson [(``Fixtures.neverIncreases).toString]
  ]
#guard Fixtures.rulebook.laws.map (·.source)
  == [
    some ``Fixtures.refuseOverdraft, some ``Fixtures.payWithdrawal, some ``Fixtures.neverIncreases
  ]

-- A fixture is part of the story, not part of the public action list.
#guard (catalog.filter (fun x => x.getObjValD "kind" == .str "action")).map (·.getObjValD "title")
  == #[.str "withdraw"]
#guard catalog.any fun x =>
  x.getObjValD "kind" == .str "transition" && x.getObjValD "name" == .str "neverIncreases"
#guard (entries Book.rulebook.catalog).any fun x =>
  x.getObjValD "key" == .str "number" && x.getObjValD "chapter" == .str "ReglurTests.Book.Accounts"

private def unsafeTitle := "</script><p>not markup</p>"
private def report := { Fixtures.rulebook with name := unsafeTitle }.report

-- Check the document itself, excluding both scripts and embedded report data.
#guard report.toOption.any fun html => Id.run do
  let [_, rest] := html.splitOn "<article>"
    | return false
  let [body, _] := rest.splitOn "</article>"
    | return false
  return body.contains "&lt;/script&gt;" && body.contains "class=\"step-table\""
    && body.contains "Model decisions" && body.contains "Governing rules" && body.contains "Used by"
    && body.contains "data-layer=\"Visual\"" && body.contains "<details class=\"inspection\""
    && body.contains "<details class=\"formal\" data-layer=\"Lean\"" && body.contains "data-decl="
    && body.contains "id=\"S01\"" && body.contains "href=\"#A01\"" && ! body.contains "<script"
#guard report.toOption.any fun html =>
  ! html.contains unsafeTitle && html.contains "\\u003c/script>"
    && html.contains "setup: an account with 100" && ! html.contains "id=\"print\""
    && ! html.contains "window.print("
#guard (Fixtures.rulebook.report (some "July #1.pdf")).toOption.any fun html =>
  html.contains "href=\"./July%20%231.pdf\"" && html.contains "Print / PDF"

private def location : Reglur.SourceLocation := ⟨`Bank.pay, "Bank/Pay #1.lean", 9, 9⟩
#guard location.github "owner/book" "abc"
  == "https://github.com/owner/book/blob/abc/Bank/Pay%20%231.lean#L9"
#guard { location with lastLine := 12 }.github "owner/book" "abc" "my book"
  == "https://github.com/owner/book/blob/abc/my%20book/Bank/Pay%20%231.lean#L9-L12"

-- A custom viewer can route each handler independently of its action.
private def internalLink (s : Reglur.SourceLocation) : Option String := do
  guard (s.declaration == `Bank.pay)
  return s!"https://code.internal/{s.encodedPath}?from={s.firstLine}&to={s.lastLine}"

#guard Id.run do
  let item := Json.mkObj [("id", "Bank.transfer"), ("handler", "Bank.pay"), ("statement", "5")]
  let view :=
    Json.mkObj [
      ("file", location.file), ("firstLine", toJson 9),
      (
        "statement",
        "def pay :=\
          \n  5"
      )
    ]
  let original := item.setObjVal! "sourceView" view
  let some linked := (Reglur.Reading.linkSource internalLink original).toOption
    | return false
  return (Reglur.Reader.statement linked).render.contains
      "href=\"https://code.internal/Bank/Pay%20%231.lean?from=9&amp;to=10\""
    && (Reglur.Reading.linkSource internalLink item).toOption == some item
    && (Reglur.Reading.linkSource (fun _ => none) original).toOption == some original
    && !(Reglur.Reading.linkSource (fun _ => some "javascript:alert(1)") original).isOk

#guard !{ Fixtures.rulebook with scenarios := [("mixed", Fixtures.concurrentSetup)] }.report.isOk

#guard Id.run do
  let story :=
    Json.mkObj [
      ("id", "Story"), ("kind", "scenario"), ("title", "An example"),
      ("description", "A short note."), ("statement", "def story := do ...")
    ]
  let step := Json.mkObj [("text", "withdraw once")]
  let exampleData := Json.mkObj [("title", "An example"), ("steps", toJson [step])]
  let data := Json.mkObj [("catalog", toJson [story]), ("examples", toJson [exampleData])]
  let html := (Reglur.Reader.examples (Reglur.Reader.Book.index data)).render
  let [intro, rest] := html.splitOn "class=\"step-table\""
    | return false
  return intro.contains "A short note." && (rest.splitOn "Withdraw once").length == 2
    && ! rest.contains "withdraw once" && ! html.contains "data-layer=\"Definitions\""
    && rest.contains "View source"

-- A problem must not disappear behind a closed disclosure, even for an
-- unnamed check. Keep its selection number and distinguish unreadable results.
#guard Id.run do
  let checks :=
    ["kept", "unreadable", "broken"].zipIdx.map fun (status, i) =>
      Json.mkObj [("index", toJson i), ("status", status)]
  let step := Json.mkObj [("modelChecks", toJson checks)]
  let data :=
    Json.mkObj [
      ("checks", toJson ["First", "Second", "Third"]),
      ("examples", toJson [Json.mkObj [("steps", toJson [step])]])
    ]
  let html := (Reglur.Reader.examples (Reglur.Reader.Book.index data)).render
  return html.contains "class=\"model-checks\" open" && html.contains "1 of 3 passed"
    && html.contains "href=\"#C02\"" && html.contains "Unreadable" && html.contains "Check failed"

-- A type and two projections used by one rule still give one reference.
-- Another entity with the same field names must not acquire a button.
#guard Id.run do
  let entity := fun (id : String) =>
    Json.mkObj [
      ("kind", "entity"), ("id", id), ("name", id),
      ("fields", toJson [Json.mkObj [("name", "number")], Json.mkObj [("name", "total")]])
    ]
  let rule :=
    Json.mkObj [
      ("kind", "rule"), ("id", "balance"), ("title", "A balance"),
      (
        "refs",
        toJson [["Account", "Account"], ["number", "Account.number"], ["total", "Account.total"]]
      )
    ]
  let data :=
    Json.mkObj [
      ("catalog", toJson [entity "Account", entity "Receipt", rule]),
      ("checks", toJson ["A balance"]), ("checkSources", toJson ["balance"])
    ]
  let html := (Reglur.Reader.domain (Reglur.Reader.Book.index data)).render
  let [_, panel] := html.splitOn "class=\"reference-count\""
    | return false
  return panel.contains "1 reference to Account" && panel.contains "popover=\"auto\""
    && panel.contains "href=\"#R01\"" && panel.contains "Uses: number and total"
    && panel.contains "href=\"#C01\"" && (panel.splitOn "A balance").length == 3

private def spend : Fixtures.Scenario Unit := do
  let _ ← Fixtures.withdraw 60
  let _ ← Fixtures.withdraw 60
  pure ()

private def spending : Reglur.Process Fixtures.Model Fixtures.Action Fixtures.Returned :=
  .explore "Withdrawals" fun _ => [("Withdraw 60", .withdraw 60), ("Withdraw 40", .withdraw 40)]

private def wallet := {
  Fixtures.rulebook with
  start := Fixtures.Model.mk 100
  participants :=
    some {
      system := "Bank"
      requester := fun _ => some { role := "Customer" }
      notification := fun notice => nomatch notice
    }
  processes := [spending]
  processDepth := 2
  scenarios := [("Spend twice", spend)]
}

-- Each sibling gets the same opening balance. An identical second request
-- made after a different first request does not illustrate the same branch.
#guard Id.run do
  let .ok data := wallet.reportData
    | return false
  let children := fun (x : Json) => x.getObjValAs? (List Json) "choices"
  let .ok [process] := data.getObjValAs? (List Json) "processes"
    | return false
  let .ok [sixty, forty] := children process
    | return false
  let .ok [refused, _] := children sixty
    | return false
  let .ok [paid, _] := children forty
    | return false
  let .ok draft := paid.getObjValAs? String "draft"
    | return false
  return refused.getObjValD "response" == .str "insufficientFunds"
    && draft.contains "withdraw 40\
      \n  let result ← withdraw 60\
      \n  expect result = .paid"
    && paid.getObjValD "response" == .str "paid" && refused.getObjValD "examples" == toJson [1]
    && paid.getObjValD "examples" == .arr #[] && paid.getObjValD "choices" == .arr #[]
    && paid.getObjValD "cutoff" == .bool true && paid.getObjValD "canEnd" == .bool true
    && wallet.scripts.length == 1

private def tryAgain : Reglur.Process Fixtures.Model Fixtures.Action Fixtures.Returned where
  title := "Try a smaller amount on refusal"
  flow :=
    .andThen (.many (.optional (.step "Small" (.withdraw 40))))
      (.request "Large" (.withdraw 60) fun
        | .insufficientFunds => .step "Smaller" (.withdraw 10)
        | _ => .finish)

-- A required continuation depends on the response, not the diagram depth.
#guard (wallet.accepts tryAgain [.withdraw 60]).toOption == some true
#guard (wallet.accepts tryAgain [.withdraw 60, .withdraw 10]).toOption == some false
#guard (wallet.accepts tryAgain [.withdraw 40, .withdraw 40, .withdraw 60]).toOption == some false
#guard (wallet.accepts tryAgain [.withdraw 40, .withdraw 40, .withdraw 60, .withdraw 10]).toOption
  == some true

#guard Id.run do
  let .ok data := { wallet with processes := [tryAgain] }.reportData
    | return false
  let .ok [process] := data.getObjValAs? (List Json) "processes"
    | return false
  let .ok [small, large] := process.getObjValAs? (List Json) "choices"
    | return false
  return (small.getObjVal? "draft").toOption.isNone && (large.getObjVal? "draft").isOk

#guard !{ wallet with participants := none }.reportData.isOk
-- Two requests followed by two alternatives each cost six, including refusals.
#guard { wallet with processBudget := 6 }.reportData.isOk
#guard !{ wallet with processBudget := 5 }.reportData.isOk
#guard !{ wallet with processes := [spending, spending], processBudget := 11 }.reportData.isOk
#guard ({ wallet with processBudget := 0 }.accepts spending [.withdraw 60]).toOption == some true

-- This would expand to 837,930 choices without a shared allowance.
private def broad : Reglur.Process Fixtures.Model Fixtures.Action Fixtures.Returned :=
  .explore "Many amounts" fun _ => (List.range 30).map fun n => (s!"Withdraw {n}", .withdraw n)

#guard Id.run do
  let .error why := {
      wallet with
      processes := [broad]
      processDepth := 4
      processBudget := 60
    }.reportData
    | return false
  return why.contains "Many amounts" && why.contains "processBudget" && why.contains "processDepth"
#guard !{
  wallet with
  processes := [{ spending with flow := .step "Setup" (.givenAccount 10) }]
}.reportData.isOk
private def duplicate : Reglur.Process Fixtures.Model Fixtures.Action Fixtures.Returned :=
  ⟨"Ambiguous", .either (.step "Once" (.withdraw 10)) (.step "Again" (.withdraw 10))⟩
#guard !{ wallet with processes := [duplicate] }.reportData.isOk

private def remainingBalance : Reglur.Process Fixtures.Model Fixtures.Action Fixtures.Returned :=
  .explore "Remaining balance" fun model =>
    [("Withdraw all", .withdraw model.balance), ("Ask for too much", .withdraw 110)]

-- A refusal leaves the same inputs available; payment changes them.
#guard (wallet.accepts remainingBalance [.withdraw 110, .withdraw 100, .withdraw 0]).toOption
  == some true
#guard (wallet.accepts remainingBalance [.withdraw 100, .withdraw 100]).toOption == some false
-- The law fails only on an unillustrated path. It must still block publication.
#guard !{
  wallet with
  laws := [
    Reglur.Law.ofCheck "No forties" fun seen =>
      .ok (some (seen.action != some (toJson (Fixtures.Action.withdraw 40))))
  ]
}.reportData.isOk

-- A title cannot end the data literal or introduce a second Typst command.
private def printBook := {
  Fixtures.rulebook with
  name :=
    "\")\
      \n#panic(\"oops\")\\#[] €"
}
#guard printBook.typstReport.toOption.any fun source => Id.run do
  let first := (source.splitOn "\n").head!
  let literal := ((first.drop "#let book = json(bytes(".length).dropEnd 2).toString
  let .ok (.str data) := Json.parse literal
    | return false
  return (Json.parse data).toOption == printBook.reportData.toOption
#guard
  !{ Fixtures.rulebook with scenarios := [("mixed", Fixtures.concurrentSetup)] }.typstReport.isOk

-- A second change must prevent the report from claiming that other fields
-- stayed the same. An extra obligation must not disappear either.
inductive Status where
  | openTicket
  | allocated
deriving DecidableEq

@[entity code]
structure Ticket where
  code : Nat
  priority : Nat
  owner : Nat
  status : Status

@[domain]
structure Queue where
  tickets : List Ticket

@[invariant "Open tickets have priority twelve"]
def openPriority (queue : Queue) : Prop :=
  requirement% queue "For each ticket with status Open ticket, the priority must be 12."

example (queue : Queue)
    : openPriority queue ↔ ∀ t ∈ queue.tickets, t.status = .openTicket → t.priority = 12 :=
  Iff.rfl

/--
info: Open tickets have priority twelve

For each ticket with status “Open ticket”:
  The priority must be 12.
-/
#guard_msgs in
#eval Reglur.preview ``openPriority

def zeroPriority (ticket : Ticket) : Prop := 0 = ticket.priority
def reversedPriority (queue : Queue) : Prop :=
  ∀ t ∈ queue.tickets, .openTicket = t.status → 12 = t.priority
def extraTest (ticket : Ticket) : Prop := 0 = ticket.priority ∧ ticket.code < 12

structure Workload where
  pending : List Ticket
  limit : Nat
  paused : Bool
  stopped : Bool

def fits (work : Workload) : Prop := work.pending.length ≤ work.limit
def staysPaused (before after : Workload) : Prop :=
  (before.paused → after.paused) ∧ (before.stopped → after.stopped)
def differentFlag (before after : Workload) : Prop :=
  (before.paused → after.paused) ∧ (before.stopped → after.paused)

run_meta do
  let read := fun kind name => do Reglur.Reading.describe kind (← getConstInfo name).value?.get!
  let some [zero] ← read "invariant" ``zeroPriority
    | throwError "missing field equality"
  unless zero.requirements == ["The priority must be 0."] do
    throwError "incorrect equality"
  let original ← read "invariant" ``openPriority
  let reversed ← read "invariant" ``reversedPriority
  unless toJson original == toJson reversed do
    throwError "reversed field equality changed the reading"
  let some [bound] ← read "invariant" ``fits
    | throwError "missing list limit"
  unless bound.requirements
      == ["The number of entries in the pending list must not exceed the limit."] do
    throwError "incorrect list limit"
  let some [paused, stopped] ← read "transition" ``staysPaused
    | throwError "missing persistent flags"
  unless paused.when == "If the paused field was true"
      && stopped.requirements == ["The stopped field must stay true."] do
    throwError "incorrect persistence conditions"
  unless (← read "invariant" ``extraTest).isNone && (← read "transition" ``differentFlag).isNone do
    throwError "a partial reading concealed an obligation"

@[invariant "Allocated tickets cannot have zero priority"]
def allocatedPriority (queue : Queue) : Prop :=
  requirement% queue "For each ticket with status Allocated, the priority must not be 0."

example (queue : Queue)
    : allocatedPriority queue ↔ ∀ t ∈ queue.tickets, t.status = .allocated → t.priority ≠ 0 :=
  Iff.rfl

@[transition "Ticket priority cannot fall"]
def priorityFloor (before after : Ticket) : Prop :=
  requirement% before after "The priority must not decrease."

example (before after : Ticket) : priorityFloor before after ↔ before.priority ≤ after.priority :=
  Iff.rfl

/--
info: Ticket priority cannot fall

The priority must not decrease.
-/
#guard_msgs in
#eval Reglur.preview ``priorityFloor

/-- error: both views must have the same type; expected `Ticket`, found `Queue` -/
#guard_msgs in
example (before : Ticket) (after : Queue) : Prop :=
  requirement% before after "The priority must not increase."

/--
info: Allocated tickets cannot have zero priority

For each ticket with status “Allocated”:
  The priority must not be 0.
-/
#guard_msgs in
#eval Reglur.preview ``allocatedPriority

abbrev Minutes := Nat
abbrev Identifier := Nat

structure Window where
  identifier : Identifier
  status : Status
  elapsed : Minutes
  allowed : Minutes

example (w : Window)
    : (requirement% w "If the status is Allocated, the elapsed must not be the allowed.")
      ↔ (w.status = .allocated → w.elapsed ≠ w.allowed) :=
  Iff.rfl

/--
info: Choose a sentence:
  [apply] "If the status is Allocated, the elapsed must be {number}."
  [apply] "If the status is Allocated, the elapsed must be the allowed."
  [apply] "If the status is Allocated, the elapsed must not be {number}."
  [apply] "If the status is Allocated, the elapsed must not be the allowed."
---
error: complete the requirement using the fields of `Window`
-/
#guard_msgs in
example (w : Window) : Prop :=
  requirement% w "If the status is Allocated, the elapsed must {obligation}."

inductive AssignmentDecision where
  | accept
  | deferTicket
  | reject
deriving DecidableEq

@[rule "An allocated ticket cannot be accepted again"]
def noRepeat (ticket : Ticket) (answer : AssignmentDecision) : Prop :=
  requirement% ticket answer "If the status is Allocated, the response must not be Accept."

private def assignmentRules := rules_for% [noRepeat]
#guard ! assignmentRules.permits ⟨1, 2, 3, .allocated⟩ .accept
#guard assignmentRules.permits ⟨1, 2, 3, .allocated⟩ .deferTicket
#guard assignmentRules.permits ⟨1, 2, 3, .allocated⟩ .reject
#guard assignmentRules.permits ⟨1, 2, 3, .openTicket⟩ .accept

/--
info: An allocated ticket cannot be accepted again

If the status is “Allocated”:
  The response must not be “Accept”.
-/
#guard_msgs in
#eval Reglur.preview ``noRepeat

/--
info: Choose a sentence:
  [apply] "For each ticket with status Open ticket, the {field} must be {number}."
  [apply] "For each ticket with status Allocated, the {field} must be {number}."
---
error: complete the requirement using the fields of `Queue`
-/
#guard_msgs in
example (queue : Queue) : Prop :=
  requirement% queue "For each ticket with status {value}, the {field} must be {number}."

/-- error: finish the requirement with a natural number and a full stop, for example `0.` -/
#guard_msgs in
example (queue : Queue) : Prop :=
  requirement% queue "For each ticket with status Allocated, the priority must be -1."

namespace Ambiguous
inductive Phase where
  | onHold
  | on_hold

@[entity code]
structure Job where
  code : Nat
  phase : Phase

@[domain]
structure Board where
  jobs : List Job

/-- error: ambiguous requirement: 2 meanings in `Board` -/
#guard_msgs in
example (board : Board) : Prop :=
  requirement% board "For each job with phase On hold, the code must be 1."
end Ambiguous

structure Request where
  before : Queue
  code : Nat
  priority : Nat
  accepted : Bool

def Request.result (r : Request) : Queue :=
  if r.accepted then {
    r.before with
    tickets :=
      r.before.tickets.map fun t => if t.code = r.code then { t with priority := r.priority } else t
  }
  else
    r.before

def Request.alsoReassign (r : Request) : Queue :=
  if r.accepted then {
    r.before with
    tickets :=
      r.before.tickets.map fun t =>
        if t.code = r.code then { t with priority := r.priority, owner := 0 } else t
  }
  else
    r.before

@[rule "Update the priority"]
def reprioritise (r : Request) (effect : Reglur.Effect Queue Bool) := effect.after = r.result
def reassign (r : Request) (effect : Reglur.Effect Queue Bool) := effect.after = r.alsoReassign
@[rule "Update the queue and confirm the change"]
def extra (r : Request) (effect : Reglur.Effect Queue Bool) :=
  effect.after = r.result ∧ effect.returned = true

run_meta do
  let text := (← Reglur.preview ``extra).pretty
  unless text.contains "No complete English reading" && text.contains "(r : Request)"
      && text.contains "effect.after = r.result" && text.contains "effect.returned = true" do
    throwError "expected the full typed statement instead of a partial reading: {text}"

def Queue.ticket (q : Queue) (code : Nat) := q.tickets.find? (·.code == code)

namespace Allocation

structure Change where
  before : Queue
  code : Nat
  target : Status

inductive Answer where
  | changed
  | refused
deriving DecidableEq

def Change.response (r : Change) : Answer :=
  match r.before.ticket r.code with
  | none => .refused
  | some t =>
    match t.status, r.target with
    | .openTicket, .allocated => if t.priority = 0 then .refused else .changed
    | _, _ => .refused

def Change.accepted (r : Change) := r.response == .changed

def Change.result (r : Change) : Queue :=
  if r.accepted then {
    tickets :=
      r.before.tickets.map fun t => if t.code = r.code then { t with status := r.target } else t
  }
  else
    r.before

def decision (r : Change) (e : Reglur.Effect Queue Answer) := e.returned = r.response
def update (r : Change) (e : Reglur.Effect Queue Answer) := e.after = r.result

run_meta do
  let mut rules := #[]
  for name in [``decision, ``update] do
    let some clauses ← Reglur.Reading.describe "rule" (← getConstInfo name).value?.get!
      | throwError "expected a reading for {name}"
    for c in clauses do
      rules := rules.push (name, c)
  let edge := Reglur.Reading.edgeEvidence rules ``Ticket.status
  let [explanation] := edge ``Status.openTicket ``Status.allocated
    | throwError "missing allocation"
  let [first, last] := explanation.outcomes
    | throwError "missing guard or fallback"
  unless !first.accepted && last.accepted && (edge ``Status.allocated ``Status.openTicket).isEmpty
      && (Reglur.Reading.transitionLabel [explanation]).condition.isEmpty do
    throwError "a refused change must not establish an edge"

end Allocation

structure Merge where
  before : Queue
  source : Nat
  destination : Nat

inductive Reply where
  | unknown
  | sameTicket
  | lowerPriority
  | merged

def Merge.refusal (r : Merge) : Option Reply :=
  match r.before.ticket r.source, r.before.ticket r.destination with
  | some a, some b =>
    if r.source = r.destination then
      some .sameTicket
    else if a.priority < b.priority then
      some .lowerPriority
    else
      none
  | _, _ => some .unknown

@[rule "Give the first applicable reason"]
def mergeDecision (r : Merge) (effect : Reglur.Effect Queue Reply) :=
  effect.returned = r.refusal.getD .merged

run_meta do
  let data ← Reglur.Sugar.catalogFor `ReglurTests.Report [] #[] #[]
  let helpers := (data.getArr?.toOption.getD #[]).filter (·.getObjValD "kind" == .str "definition")
  let ids := helpers.map (·.getObjValD "id")
  let some helper := helpers.find? (·.getObjValD "id" == .str (``Request.result).toString)
    | throwError "missing result definition"
  let .ok text := helper.getObjValAs? String "statement"
    | throwError "missing definition text"
  unless text.contains "(r : Request)" && text.contains "(t : Ticket)" do
    throwError "expected types for the request and mapped ticket: {text}"
  for name in [``Request.result, ``Merge.refusal, ``Queue.ticket] do
    unless ids.count (.str name.toString) == 1 do
      throwError "expected one definition of {name}"
  for name in [``Request.alsoReassign, ``Queue.tickets, ``Ticket.code] do
    if ids.contains (.str name.toString) then throwError "unexpected helper {name}"
  let read : Name → MetaM (Option Reglur.Reading.Clauses) := fun name => do
    Reglur.Reading.describe "rule" (← getConstInfo name).value?.get!
  let some [yes, no] ← read ``reprioritise
    | throwError "expected both branches of a ticket update"
  if yes.meaning.isSome then throwError "an input flag does not define acceptance"
  unless yes.requirements.any (·.contains "requested priority")
      && no.requirements == ["The queue must stay the same."] do
    throwError "the reading lost the changed field or the unchanged branch"
  for name in [``reassign, ``extra] do
    unless (← read name).isNone do
      throwError "partial reading of {name}"
  let some [table] ← read ``mergeDecision
    | throwError "missing decision table"
  unless table.decisions.map (·.response)
      == ["“Unknown”", "“Same ticket”", "“Lower priority”", "“Merged”"] do
    throwError "the table lost the refusal priority or the default response"
  unless table.decisions.any
      (·.condition == "The source ticket priority is less than the destination ticket priority") do
    throwError "the table must distinguish the two tickets"

@[entity code]
structure Assignment where
  code : Nat
  owner : Nat
  priority : Nat

@[relationship .manyToOne]
def assigned (a : Assignment) (t : Ticket) : Prop := a.code = t.code

@[domain]
structure Board where
  tickets : List Ticket
  assignments : List Assignment

def consistent (board : Board) : Prop :=
  ∀ t ∈ board.tickets,
    (t.status = .allocated ↔ ∃ a ∈ board.assignments, assigned a t)
      ∧ ∀ a ∈ board.assignments, assigned a t → a.owner = t.owner ∧ a.priority = t.priority

def mismatched (board : Board) : Prop :=
  ∀ t ∈ board.tickets,
    (t.status = .allocated ↔ ∃ a ∈ board.assignments, assigned a t)
      ∧ ∀ a ∈ board.assignments, assigned a t → a.owner = t.owner ∧ a.priority = t.owner

def oneWay (board : Board) : Prop :=
  ∀ t ∈ board.tickets,
    (t.status = .allocated → ∃ a ∈ board.assignments, assigned a t)
      ∧ ∀ a ∈ board.assignments, assigned a t → a.owner = t.owner

run_meta do
  let read : Name → MetaM (Option Reglur.Reading.Clauses) := fun name => do
    Reglur.Reading.describe "invariant" (← getConstInfo name).value?.get!
  let some [clause] ← read ``consistent
    | throwError "expected a reading of related records"
  unless clause.when == "For each ticket"
      && clause.requirements
        == [
          "If the status is “Allocated”, at least one assignment must have the same code as the \
            ticket.",
          "For any other status, there must be no assignment with that code.",
          "Every assignment with that code must match the ticket’s owner and priority."
        ] do
    throwError "lost a direction of the equivalence or a field comparison"
  for name in [``mismatched, ``oneWay] do
    if (← read name).isSome then throwError "misleading reading of {name}"

structure Selection where
  choices : List Status

def selected (input : Selection) (response : Reply) : Prop :=
  .allocated ∈ input.choices ∧ .openTicket ∉ input.choices → response = .merged

def differentLists (input : Selection) (response : Reply) : Prop :=
  .allocated ∈ input.choices ∧ .openTicket ∉ input.choices.reverse → response = .merged

def rejectDuplicates (board : Board) (response : Reply) : Prop :=
  response ≠ .unknown → (board.tickets.map (·.code)).Nodup

def extraConstraint (board : Board) (response : Reply) : Prop :=
  response ≠ .unknown → (board.tickets.map (·.code)).Nodup ∧ board.assignments ≠ []

def directDecision (ticket : Ticket) (response : Reply) : Prop :=
  response = if ticket.status = .allocated then .merged else .unknown

def textDecision (ticket : Ticket) (response : String) : Prop :=
  response = if ticket.status = .allocated then "Merged" else "not \"Merged\""

def constrainedDecision (ticket : Ticket) (response : Reply) : Prop :=
  ticket.priority = 1 → response = if ticket.status = .allocated then .merged else .unknown

structure Submission extends Request where
  owner : Nat

def register (r : Submission) (e : Reglur.Effect Queue Status) : Prop :=
  e.after.tickets = ⟨r.code, r.priority, r.owner, e.returned⟩ :: r.before.tickets

def swapped (r : Submission) (e : Reglur.Effect Queue Status) : Prop :=
  e.after.tickets = ⟨r.code, r.owner, r.priority, e.returned⟩ :: r.before.tickets

structure Confirmation where
  code : Nat
  priority : Nat
  response : Reply

structure Repeat extends Submission where
  original : Confirmation
  other : Confirmation

def retry (r : Repeat) (e : Reglur.Effect Queue Reply) : Prop :=
  e.after = r.before
    ∧ e.returned
      = if r.code = r.original.code ∧ r.priority = r.original.priority then
          r.original.response
        else
          .unknown

def wrongRecord (r : Repeat) (e : Reglur.Effect Queue Reply) : Prop :=
  e.after = r.before
    ∧ e.returned
      = if r.code = r.original.code ∧ r.priority = r.other.priority then
          r.original.response
        else
          .unknown

structure DetailedQueue where
  ticketsAwaitingAssignmentToAnAvailableMemberOfTheSupportTeam : List Nat

def keepDetails (before after : DetailedQueue) : Prop :=
  ∀ n ∈ before.ticketsAwaitingAssignmentToAnAvailableMemberOfTheSupportTeam,
    n ∈ after.ticketsAwaitingAssignmentToAnAvailableMemberOfTheSupportTeam

def kept (before after : List Nat) : Prop := ∀ n ∈ before, n ∈ after
def subset (before after : List Nat) : Prop := ∀ n ∈ after, n ∈ before

def Queue.totalPriority (q : Queue) := (q.tickets.map (·.priority)).sum
def Queue.openPriority (q : Queue) :=
  ((q.tickets.filter (·.status == .openTicket)).map (·.priority)).sum
def Queue.size (q : Queue) := q.tickets.length
def samePriority (before after : Queue) := after.totalPriority = before.totalPriority
def sameOpenPriority (before after : Queue) := after.openPriority = before.openPriority
def noGrowth (before after : Queue) := after.size ≤ before.size

run_meta do
  let read := fun name => do Reglur.Reading.describe "transition" (← getConstInfo name).value?.get!
  unless (← read ``kept).isSome && (← read ``subset).isNone do
    throwError "preservation must distinguish the old list from the new list"
  if (← read ``keepDetails).isSome then throwError "published an overlong requirement"
  let some [total] ← read ``samePriority
    | throwError "missing calculated value"
  let some [filtered] ← read ``sameOpenPriority
    | throwError "missing filtered value"
  let some [count] ← read ``noGrowth
    | throwError "missing count"
  unless total.meaning.bind (·.explanation) == some "The sum of all ticket priorities."
      && count.meaning.bind (·.explanation) == some "The number of entries in the tickets list."
      && filtered.meaning.map (·.declaration) == some ``Queue.openPriority
      && (filtered.meaning.bind (·.explanation)).isNone do
    throwError "a filtered sum must not be explained as a sum over all tickets"

run_meta do
  let read : Name → MetaM (Option Reglur.Reading.Clauses) := fun name => do
    Reglur.Reading.describe "rule" (← getConstInfo name).value?.get!
  let some [choice] ← read ``selected
    | throwError "expected a membership reading"
  let some [direct] ← read ``directDecision
    | throwError "expected a direct decision table"
  unless direct.decisions.map (·.response) == ["“Merged”", "“Unknown”"] do
    throwError "lost the default response"
  let some [text] ← read ``textDecision
    | throwError "expected a string decision"
  unless text.decisions.map (·.response) == ["\"Merged\"", "\"not \\\"Merged\\\"\""] do
    throwError "lost the distinction between an enumeration and literal text"
  if (← read ``constrainedDecision).isSome then throwError "dropped the outer condition"
  unless choice.when == "If the list of choices includes “Allocated” but not “Open ticket”" do
    throwError "lost a negative membership condition"
  let some [reject] ← read ``rejectDuplicates
    | throwError "expected a uniqueness reading"
  unless reject.when.contains "fails"
      && reject.requirements == ["Each ticket must have a unique code."] do
    throwError "the response is required on a violation, not on success"
  let some [entry] ← read ``register
    | throwError "missing first entry"
  unless entry.requirements.any (·.contains "code, priority, and owner")
      && entry.requirements.any (·.contains "status field")
      && entry.requirements.any (·.contains "same order") do
    throwError "lost a source or the order of earlier entries"
  let some [repeatTable] ← read ``retry
    | throwError "missing retry conditions"
  unless repeatTable.requirements == ["The queue must stay the same in both cases."]
      && repeatTable.decisions.map (·.condition)
        == ["The code and priority match the original confirmation", "Otherwise"]
      && repeatTable.decisions.map (·.response)
        == ["The response from the original confirmation", "“Unknown”"] do
    throwError "lost the unchanged view or the original response"
  for name in [``differentLists, ``extraConstraint, ``swapped, ``wrongRecord] do
    if (← read name).isSome then throwError "partial reading of {name}"

end ReglurTests.Report
