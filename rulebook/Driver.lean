import ReglurSpec.Domain
import DriverProtocol
import Exchange

/-!
Use the registered relationships to check the definition's own references
and keys. Use the same identity and bounds checks as the attribute handlers.
The driver never imports `ReglurSpec.Validation` or its expected response function.
-/

open ReglurSpec Reglur.Domain

def checkBounds (c : Cardinality) : Bool := (Bounds.mk c.minimum c.maximum).wellFormed

def validateDefinition (book : DomainDefinition) : Bool :=
  decide (domain_valid% book [sourceEntity, targetEntity])
    && book.entities.all (fun e => hasIdentityField e.fields.toArray e.identity)
    && book.relationships.all (fun r => checkBounds r.perSource && checkBounds r.perTarget)

-- These two rules are inputs to the resolver, not requirements on Reglur.
@[rule "Include the chapter"]
def includeIt (_ : Unit) (included : Bool) : Prop := included = true

@[rule "Omit the chapter"]
def omitIt (_ : Unit) (included : Bool) : Prop := included = false

def resolveChapter (requirements : List Decisions.Requirement) : Response :=
  let selected : Reglur.Rules Unit Bool :=
    ⟨requirements.flatMap fun
      | .includeChapter => (rules_for% [includeIt]).requirements
      | .omitChapter => (rules_for% [omitIt]).requirements⟩
  match selected.resolve () [true, false] with
  | .unique true => .includeChapter
  | .unique false => .omitChapter
  | .ambiguous => .ambiguous
  | .conflict => .conflict

example : resolveChapter [] = .ambiguous := by decide
example : resolveChapter [.includeChapter] = .includeChapter := by decide
example : resolveChapter [.omitChapter] = .omitChapter := by decide
example : resolveChapter [.includeChapter, .omitChapter] = .conflict := by decide
example : resolveChapter [.omitChapter, .includeChapter] = .conflict := by decide

def main (args : List String) : IO Unit := do
  DriverProtocol.serveAction fun action => do
    if let .ok request := action.getObjVal? "publish" then
      let format ← request.getObjValAs? Commands.Format "format"
      let data ← Courses.rulebook.reportData
      match format with
      | .html =>
        let edition ← Courses.rulebook.report
        unless edition.startsWith "<!doctype html>" && edition.contains "Add twice" do
          throw "missing online course HTML edition"
        return Response.htmlReport
      | .typst =>
        let edition ← Courses.rulebook.typstReport
        unless edition.startsWith
            ("#let book = json(bytes(" ++ (Lean.toJson data.compress).compress ++ "))") do
          throw "missing online course Typst edition"
        return Response.typstSource
    if let .ok request := action.getObjVal? "runScenario" then
      let (passed, _) ← Exchange.observeTotals (← request.getObjValAs? Nat "finalTotal")
      return if passed then Response.scenarioPassed else .scenarioFailed
    if let .ok request := action.getObjVal? "checkLaw" then
      let (_, kept) ← Exchange.observeTotals (← request.getObjValAs? Nat "finalTotal")
      return if kept then Response.lawKept else .lawBroken
    if let .ok request := action.getObjVal? "validate" then
      let valid := validateDefinition (← request.getObjValAs? DomainDefinition "book")
      return if valid then Response.accepted else .rejected
    let request ← action.getObjVal? "resolve"
    let requirements ← request.getObjValAs? (List Decisions.Requirement) "requirements"
    return resolveChapter
      (if args.contains "--first-only" then requirements.take 1 else requirements)
  -- Exercise the runner's supervision after the last successful reply.
  if args.contains "--stall-on-stop" then IO.sleep 30000
  if args.contains "--fail-on-stop" then throw (IO.userError "failed during disposal")
