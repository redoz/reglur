import ReglurSpec

/-! Record what the self-rulebook inspected and what its driver actually reported. -/

open Lean ReglurSpec Reglur.Reader

namespace SelfAudit
open Reglur.Audit

private def finding : Reglur.CheckResult → Evidence.Finding
  | .kept => .kept
  | .broken => .broken
  | .unreadable => .unreadable
  | .incomplete => .incomplete

private def trace (e : Evaluation) : Evidence.Trace :=
  ⟨e.run, e.scenario, e.step, e.check, e.expected.compress, e.actual.compress, finding e.result⟩

private abbrev Findings := Std.HashMap String (Array Evaluation)

private def verifyAttribution (report : Json) (findings : Findings) : Except String Unit := do
  let mut runs : List (String × Nat) := []
  let mut observations := []
  for (attempt, number) in (entries report "attempts").zipIdx 1 do
    let some run ← attempt.getObjValAs? (Option String) "run"
      | do
        unless (entries attempt "observations").isEmpty
            && text attempt "outcome" == "not started" do
          throw "missing run identity"
        continue
    if runs.lookup run |>.isSome then throw s!"duplicate run: {run}"
    runs := (run, number) :: runs
    for step in entries attempt "observations" do
      let position ← step.getObjValAs? Nat "step"
      let views ← (step.getObjValD "after").getObj?
      let values :=
        views.toList.map fun (name, value) =>
          Execution.Observations.Observation.mk name value.compress
      let replies :=
        if field step "together" == .bool true then
          (entries step "returned").toList.map Json.compress
        else
          [(field step "returned").compress]
      let notices ← step.getObjValAs? (Option (List Json)) "announced"
      let actual : Execution.Observations.Report :=
        ⟨replies, notices.map (·.map Json.compress), values⟩
      observations := Execution.Observation.mk (number, position) actual :: observations
  let mut checks := []
  let mut evaluations := []
  for item in entries report "checks" do
    let code ← item.getObjValAs? String "code"
    let source ← item.getObjValAs? String "requirement"
    checks := Authoring.Check.mk code (some source) :: checks
    let some saved := findings[source]?
      | throw s!"unknown requirement: {source}"
    let results ← item.getObjValAs? (Array Evaluation) "evaluations"
    unless results.map trace == (saved.filter (·.check == code)).map trace do
      throw s!"driver results for {code} disagree with {source}"
    for result in results do
      let some run := runs.lookup result.run
        | throw s!"unknown run: {result.run}"
      evaluations :=
        Evidence.Evaluation.mk (evaluations.length + 1) (run, result.step) code
            (finding result.result)
          :: evaluations
  let mut inspections := []
  for row in entries report "requirements" do
    let count ← row.getObjValAs? Nat "inspections"
    if count > 0 then
      inspections := Evidence.Inspection.mk (← row.getObjValAs? String "id") count :: inspections
  unless decide (Evidence.attributable ⟨checks, observations, evaluations, inspections⟩) do
    throw "driver evidence does not resolve to a unique check and observation"

private def verifyResults (data report : Json) (events : Array Reglur.DriverEvaluation)
    : Except String Findings := do
  let examples := entries data "examples"
  let mut remaining := events.toList
  let mut findings : Findings := {}
  for row in entries report "requirements" do
    let id ← row.getObjValAs? String "id"
    if findings.contains id then throw s!"duplicate requirement: {id}"
    let (observed, others) :=
      remaining.partition fun e =>
        (rulebook.laws[e.selection - 1]?.bind (·.source)) == some id.toName
    remaining := others
    let saved ← row.getObjValAs? (Array Evaluation) "evaluations"
    findings := findings.insert id saved
    unless observed.length == saved.size do
      throw s!"incorrect number of driver results for {id}"
    for event in observed, result in saved do
      let some story := examples[event.scenario - 1]?
        | throw "missing written scenario"
      let some step := (entries story "steps")[event.step - 1]?
        | throw "missing written step"
      let expected : Evidence.Trace := ⟨
        event.run,
        s!"S{num event.scenario}",
        event.step,
        s!"C{num event.selection}",
        (field step "response").compress,
        event.returned.compress,
        finding event.result
      ⟩
      unless (rules_for% [Evidence.trace]).permits expected (trace result) do
        throw s!"incorrect driver result for {id} in {event.run}"
  unless remaining.isEmpty do
    throw "the audit omitted a driver result"
  return findings

private def verifyInventory (book : Book) (rows : Array Requirement) (saved : Findings)
    : Except String Unit := do
  let selections := entries book.data "checkSources"
  let ids := book.requirements.map (text · "id")
  for source in selections do
    unless ids.contains (str source) do
      throw s!"unidentified driver check: {source}"
  for row in rows do
    let some results := saved[row.id]?
      | throw s!"missing requirement: {row.id}"
    let findings :=
      Evidence.Observations.mk row.inspections (results.toList.map fun e => finding e.result)
    unless (rules_for% [Evidence.implementationEvidence]).permits findings
        (row.inspections > 0, row.evaluated) do
      throw s!"incorrect classification: {row.id}"
  let listed := rows.toList.map (·.id.toName)
  let declared :=
    (entries book.data "catalog").filter fun entry =>
      ["rule", "invariant", "transition"].contains (text entry "kind")
  unless saved.size == rows.size && declared.size == rows.size
      && (rules_for% [Evidence.inventory]).permits (ids.toList.map String.toName) listed do
    throw "the inventory lost or repeated a requirement"

-- A change to this list should explain which conformance check moved or retired.
private def baseline : Evidence.Coverage := (
  [
    ``Authoring.knownRequirements, ``Authoring.knownChapters, ``Authoring.namedInputs,
    ``Authoring.evidenceTargets, ``Authoring.evidenceLinks, ``Publication.actionDeclarations,
    ``Publication.knownParticipants, ``Publication.goalContract, ``Publication.goalExamples,
    ``Composition.ownership, ``Decisions.published, ``Evidence.conclusion, ``Evidence.illustration,
    ``Evidence.selection, ``Evidence.missingLinks,
    ``Publication.readingLayers, ``Publication.actionMap, ``Publication.exhaustiveMap,
    ``Publication.capabilities, ``Publication.sourceLink,
    ``Publication.printEdition, ``Publication.leanSource, ``Publication.itemNumbers,
    ``Publication.sourceLines, ``Publication.domainSource, ``Publication.typePreview,
    ``Publication.examples,
    ``Publication.stepNumbers, ``Publication.stepReferences, ``Publication.occurrences,
    ``Publication.vocabulary, ``Publication.visibleNote,
    ``Publication.pdfLink, ``Publication.domainNotes, ``Publication.conceptMap,
    ``Publication.domainViews, ``Publication.memberships,
    ``Publication.associationEnds, ``Publication.runDiagram, ``Publication.transitionProofs,
    ``Publication.English.priority, ``Publication.English.concise,
    ``Protocol.Vocabulary.definitions, ``Protocol.Vocabulary.interfaceShape,
    ``Protocol.Vocabulary.header,
    ``Recording.expectations, ``Recording.separateSetup, ``Recording.scriptTitles,
    ``Recording.completeRequests, ``Recording.oneScript, ``Recording.correspondence
  ],
  [
    ``Validation.entityNames, ``Validation.identityField,
    ``Validation.Relationships.relationshipNames,
    ``Validation.Relationships.endpoints, ``Validation.Relationships.bounds, ``Validation.accept,
    ``Decisions.ambiguous, ``Decisions.inclusion, ``Decisions.omission, ``Decisions.conflict,
    ``Commands.htmlEdition, ``Commands.typstEdition, ``Commands.matchesTotal,
    ``Commands.differsFromTotal, ``Commands.nondecreasing, ``Commands.decreased
  ]
)

private def checkBaseline (current : Evidence.Coverage) : Except String Unit := do
  let lost := Reglur.Audit.lost baseline current
  unless (rules_for% [Evidence.lostEvidence]).permits (baseline, current) lost do
    throw "incorrect comparison with the conformance baseline"
  unless lost == ([], []) do
    throw s!"Lost inspections: {lost.1}. Lost driver checks: {lost.2}."

#guard (checkBaseline baseline).isOk
#guard !(checkBaseline (baseline.1.tail, baseline.2)).isOk
#guard !(checkBaseline (baseline.1, baseline.2.tail)).isOk
#guard !(checkBaseline (baseline.1, ``Evidence.combinedStatus :: baseline.2.tail)).isOk

private def inspectLinks (book audit : String) (rows : Array Requirement) (saved : Findings)
    : Except String Unit := do
  let forward := (book.splitOn "href=\"audit.html#").drop 1
  let body := (audit.splitOn "<section id=\"scope\">").headD ""
  let sections := (body.splitOn "<div class=\"audit-entry\" id=\"").drop 1
  unless forward.length == rows.size && sections.length == rows.size do
    throw "the audit and the rulebook must link every requirement"
  for row in rows, link in forward, entry in sections do
    let number := (entry.splitOn "\"").headD ""
    let some back := (entry.splitOn "href=\"")[1]?
      | throw s!"missing return link for {number}"
    let urls := ("audit.html#" ++ (link.splitOn "\"").headD "", (back.splitOn "\"").headD "")
    unless row.code == number && (rules_for% [Evidence.auditLinks]).permits number urls do
      throw s!"incorrect audit links for {row.code}"
    let links : Evidence.Links :=
      ⟨!row.illustrations.isEmpty, !row.selections.isEmpty, !row.proofs.isEmpty⟩
    let headings :=
      (if row.inspections > 0 then ["Output inspections"] else []) ++ Evidence.headings links
    let shown := ((entry.splitOn "<dt>").drop 1).map fun part => (part.splitOn "</dt>").headD ""
    unless shown == headings do
      throw s!"incorrect audit headings for {row.code}"
    let tables := (entry.splitOn "<table class=\"responses\">").drop 1
    let results := saved.getD row.id #[]
    unless tables.length == results.size do
      throw s!"missing response comparison for {row.code}"
    for table in tables, e in results do
      let body := (table.splitOn "</table>").headD ""
      let cells := fun tag =>
        ((body.splitOn tag).drop 1).map fun part => (part.splitOn "<").headD ""
      let columns := (cells "<th scope=\"col\">", body.contains "<caption>")
      let values :=
        [e.expected, e.actual].map fun v =>
          (Html.text
            (if (fromJson? (α := Response) v).isOk then label (str v) else v.compress)).render
      unless columns == Evidence.responseColumns (trace e) && cells "<td>" == values do
        throw s!"incorrect response comparison for {row.code} in {e.run}"

def verify (edition : Reglur.Audit.Publication) (events : Array Reglur.DriverEvaluation)
    : IO Unit := do
  let rows := edition.report.requirements
  let read := fun (name : String) => IO.FS.readFile (edition.directory / name)
  let json ← IO.ofExcept (Json.parse (← read "audit.json"))
  let saved ← IO.ofExcept (verifyResults edition.data json events)
  IO.ofExcept (verifyAttribution json saved)
  IO.ofExcept (verifyInventory (Book.index edition.data) rows saved)
  IO.ofExcept (inspectLinks (← read "index.html") (← read "audit.html") rows saved)
  if edition.report.status == 0 then IO.ofExcept (checkBaseline (coverage rows))

end SelfAudit

def main (args : List String) : IO UInt32 := do
  let directory :: driver :: rest := args
    | do
      IO.eprintln "usage: audit DIRECTORY DRIVER [ARGUMENTS...]"
      return 2
  let inspections ← IO.ofExcept (inspectEdition rulebook)
  let events ← IO.mkRef #[]
  Reglur.Audit.run rulebook directory driver rest.toArray (← Reglur.randomWord) {
    selection := { mode := some .laws }
    inspections
    observe := fun position step => events.modify (· ++ step.evaluations position)
    verify := fun edition => do SelfAudit.verify edition (← events.get)
  }
