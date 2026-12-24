import ReglurSpec.Execution
import ReglurSpec.Unicode

namespace ReglurSpec.Authoring

/-- Take the last component of the declaration name. For a function, keep its spelling. For a request structure, apply the full unconditional Unicode 15.1 lowercase mapping only to the first scalar.

URLLine becomes uRLLine. Þing becomes þing. İD becomes i followed by U+0307 and D.

Use decoded names in the catalog and title placeholders. For example, {港} refers to the field «港». Neither the handler name nor the title determines the step name. -/
@[rule "The scenario call, action case and vocabulary entry must share the same short name."]
def stepName (declaration : Lean.Name × Bool) (name : String) : Prop :=
  let short := declaration.1.getString!
  name = if declaration.2 then Unicode.lowerInitial short else short

structure Signature where
  requestStructure : Bool
  fixture : Bool
  handlers : Nat
  inputs : List String
  placeholders : List String

/-- Write @[action "deposit {cents}"] on a parameterless structure Deposit. Its fields become inputs to deposit. Bind Deposit to exactly one @[handler] function that takes the model and request.

Alternatively, tag a function Model.deposit that takes the model followed by its inputs.
Use @[event] for an occurrence without a requester. Both the structure and function forms accept events.
@[fixture] requires a function. Do not tag a handler as a step.

Reglur must reject nested, unmatched or empty braces. -/
@[invariant "Each step must have exactly one implementation. Each title placeholder must name an input."]
def implementation (signature : Signature) : Prop :=
  (signature.requestStructure → signature.fixture = false) ∧
    signature.handlers = (if signature.requestStructure then 1 else 0) ∧
    ∀ name ∈ signature.placeholders, name ≠ "" ∧ name ∈ signature.inputs

structure StepInput where
  requestField : Bool
  hasDefault : Bool

inductive AssemblyProblem where
  | missingActions | ambiguousActions | existingBook
  | repeated (field : String) | unknown (field : String)
deriving DecidableEq, Repr

def firstFieldProblem (fields : List String) : Option AssemblyProblem := Id.run do
  let mut assigned := ["name", "chapters", "catalog", "start", "perform", "isFixture", "stepKind", "stepSource",
                       "observers", "scenarios", "vocabulary", "title"]
  for field in fields do
    if assigned.contains field then return some (.repeated field)
    unless ["laws", "pickAction", "randomScenarios", "shortest", "longest", "participants", "processes", "processDepth", "processBudget", "fieldFormats"].contains field do
      return some (.unknown field)
    assigned := field :: assigned
  return none

structure Assembly where
  visibleSets : Nat
  localSet : Bool
  existingBook : Bool
  fields : List String

@[rule "Reglur must check the action selection, existing rulebook and field names in that order."]
def assemblyProblem (request : Assembly) (first : Option AssemblyProblem) : Prop :=
  first = if request.visibleSets == 0 then some .missingActions
          else if request.visibleSets > 1 && !request.localSet then some .ambiguousActions
          else if request.existingBook then some .existingBook
          else firstFieldProblem request.fields

run_meta do
  Lean.addDocStringCore ``assemblyProblem ("Inside a namespace, write chapter followed by a string literal. Optionally add where description := followed by one string literal. An unknown or second field is a syntax error. Check the namespace first. Next, reject an empty title or one containing only ASCII whitespace. Then reject a second declaration in the same namespace. Different chapters may share a title. When reopening the namespace, omit chapter.\n\n" ++
    "At declare_actions, check visible step signatures before excluding models already assembled. Reject problems in this order:\n\n1. An empty selection.\n2. Duplicate step names.\n3. Different models.\n4. Incompatible response or announcement types.\n\n" ++
    "A second command cannot extend an existing Action. Use at most one starting from expression of the model type. If the original function shadows a generated call in a reopened namespace, qualify the call.\n\n" ++
    "At declare_rulebook, write a literal title. The title may be empty. Prefer the current namespace's Action. Otherwise, require exactly one visible set. Reject an existing rulebook in this namespace. After an optional where, write indented field assignments in any order. An empty block is valid.\n\n" ++
    "Before gathering observers or elaborating values, check keys in source order. Report the first invalid key at that key. Generated fields already have assignments. For example, laws := false followed by laws := [] fails at the second laws. If colour := true replaces the second assignment, the first error is unknown colour. When all keys are valid, Lean reports term errors. Diagnostic wording need not match.\n\n" ++
    "Use ordinary Lean terms in the author's scope. The fields have these defaults:\n\n- laws : List Reglur.Law defaults to [].\n- pickAction : Option (Model → Reglur.Gen Action) defaults to none. Lean coerces a picker function to some.\n- participants : Option (Reglur.Participants Action Notice) defaults to none. Use the book's announcement type for Notice.\n- The Nat fields randomScenarios, shortest and longest default to 0, 5 and 35 respectively.\n\n" ++
    "- processes : List (Reglur.Process Model Action Returned) defaults to [].\n- processDepth : Nat defaults to 4. It bounds the published paths only.\n- processBudget : Nat defaults to 10000. Count all displayed choices across processes.\n- fieldFormats : List (Lean.Name × (Nat → String)) defaults to []. Use the first matching qualified field name for a natural number in an observation. Keep its exact value for comparisons.\n\nQuay starts with four ships. Its one arrival returns five.\n\n```lean\n" ++
    (include_str "../cleanroom/declarations/Quay.lean").trimAscii.toString ++ "\n```")

inductive AttributeIssue where
  | scope | conflict | kind | braces | unknownInput
  | definition | parameters | request | secondHandler
deriving DecidableEq

structure AttributeIssues where
  handler : Bool
  problems : List AttributeIssue

/-- On each declaration, read action, event, fixture and handler attributes from left to right. Report the first problem at the offending attribute. An empty placeholder makes a title malformed. Only after the whole title parses, look up placeholders in order of appearance. -/
@[rule "Reglur must check step roles before titles. It must check the request before handler conflicts."]
def firstAttributeIssue (input : AttributeIssues) (issue : Option AttributeIssue) : Prop :=
  let order : List AttributeIssue := if input.handler then
    [.scope, .definition, .parameters, .request, .conflict, .secondHandler]
    else [.scope, .conflict, .kind, .braces, .unknownInput]
  issue = order.find? input.problems.contains

inductive StepIssue where
  | missingHandler | model | result | wrongModel | handlerArity
  | implicitInput | anonymousInput | dependentType | modelDefault | repeatedName
deriving DecidableEq

structure StepIssues where
  signature : List StepIssue
  inputs : List (List StepIssue)
  repeatedName : Bool

def stepIssue (step : StepIssues) : Option StepIssue :=
  let head := [.missingHandler, .model, .result, .wrongModel, .handlerArity].find?
    fun issue => step.signature.contains issue
  let input := step.inputs.findSome? fun issues =>
    [.implicitInput, .anonymousInput, .dependentType, .modelDefault].find? issues.contains
  head <|> input <|> (if step.repeatedName then some .repeatedName else none)

/-- At declare_actions, finish checking each signature before starting the next step. Use the request's position for its handler, regardless of the function's position.

First, require the handler for a request. Next, require an explicit model argument with a named model type. Then require an Outcome for that model. Only then check for extra handler arguments.

Check each input in declaration order. For each input, check these requirements in order:

1. The input must be explicit.
2. The input must have a name.
3. The type must be fixed.
4. Any default must be independent of the model.

Check repeated names last. Report signature problems at declare_actions. -/
@[rule "Reglur must check signatures in step order. It must check each result before the step inputs."]
def firstStepIssue (steps : List StepIssues) (issue : Option StepIssue) : Prop :=
  issue = steps.findSome? stepIssue

inductive BookIssue where
  | fieldName | annotation | observerType | modelAnnotation | interfaceType
  | displayLiteral | blank | code | display | slow | view
  | chapter | illustration | value (field : Lean.Name)
deriving DecidableEq

structure BookIssues where
  beforeObservers : List BookIssue
  observers : List (List BookIssue)
  duplicateChapter : Bool
  externalIllustration : Bool
  invalidValues : List Lean.Name

def bookIssue (issues : BookIssues) : Option BookIssue :=
  let early := [.fieldName, .annotation, .observerType, .modelAnnotation, .interfaceType].find?
    issues.beforeObservers.contains
  let observer := issues.observers.findSome? fun problems =>
    [.displayLiteral, .blank, .code, .display, .slow, .view].find? problems.contains
  early <|> observer <|>
    (if issues.duplicateChapter then some .chapter
     else if issues.externalIllustration then some .illustration
     else issues.invalidValues.head?.map .value)

@[rule "Reglur must check observers, chapters and illustration targets before field values."]
def firstBookIssue (issues : BookIssues) (issue : Option BookIssue) : Prop :=
  issue = bookIssue issues

run_meta do
  Lean.addDocStringCore ``firstBookIssue ("After selecting actions and checking for an existing rulebook, check these items in order:\n\n1. Field names.\n2. Conflicting annotations in the namespace.\n3. Observer types for model selection.\n4. Conflicts among annotations selected by model.\n\n" ++
    "Describe step inputs, the response and announcements before describing the selected observers. Check observers in declaration order. For each observer, check these items in order:\n\n1. Display name literal.\n2. Nonblank display text.\n3. Duplicate code name.\n4. Duplicate display name.\n5. Slow flag.\n6. Record view.\n\n" ++
    "Finish the vocabulary and encoders before checking for duplicate chapters. Then check illustration targets. Report observer and link errors at declare_rulebook.\n\n" ++
    "Check optional field values last, in source order. Use each field's declared type as its expected type. Keep each expression in the author's scope. Before moving to the next field, resolve postponed checks such as a missing numeral instance. Point to the offending term. Reglur must report the first error. Lean may report further problems.\n\n" ++
    "In Canal, try these changes separately:\n\n- Rename downstream to Far.upstream. Change lower to upper. Reglur reports the duplicate code name first.\n- Remove the handler. Make amount implicit. Since raiseBy comes first, Reglur reports its implicit input first.\n- Replace both 8 and [] with false. Reglur reports longest first. If you move laws above longest, Reglur reports laws first.\n\n```lean\n" ++
    (include_str "../cleanroom/declarations/Canal.lean").trimAscii.toString ++ "\n```")

structure InputBinder where
  name : String
  explicit : Bool
  fixedType : Bool
  defaultReadsModel : Bool

/-- Use global attributes. For an action function or fixture, put the named model type before the step inputs. The model binder may be anonymous. Expand grouped binders in order. At declare_actions, reject implicit, strict implicit and instance binders, including an implicit model.

Each step input must have a name distinct from the other input names. Its type must be independent of earlier values. Its default must not read the model. Request fields follow the same input rules. -/
@[rule "Each step input must be explicit. Its name must be unique among inputs. Its type must be fixed."]
def stepBinders (inputs : List InputBinder) (accepted : Bool) : Prop :=
  accepted = (decide (inputs.map InputBinder.name).Nodup && inputs.all fun b =>
    !b.name.isEmpty && b.explicit && b.fixedType && !b.defaultReadsModel)

@[rule "Callers may omit only function inputs with defaults. Reglur must always send their values."]
def mayOmit (input : StepInput) (allowed : Bool) : Prop :=
  allowed = (!input.requestField && input.hasDefault)

/-- After action, event or fixture, you may supply a literal title. Preserve an explicit empty title. Braces delimit an exact decoded input name. Do not trim the name. Do not treat doubled braces as an escape. At the attribute, reject malformed or unknown placeholders. Neither the model nor the handler's request parameter qualifies as an input. Titles may repeat or omit inputs.

At each occurrence, insert the original input value once. Show strings without quotes. Show other ordinary values as compact JSON. Do not interpret braces in a value.

Without a title, show the encoded action. For a fieldless case without a title, omit the quotes. Prefix setup with `setup: `. Fixtures have titles in examples but no action entry in the catalog. -/
@[rule "Each pair of title braces must enclose one input name. Reglur must reject unmatched braces."]
def validTitle (declaration : List String × String) (accepted : Bool) : Prop :=
  let parts := declaration.2.splitOn "{"
  accepted = (!parts.head!.contains '}' && parts.tail.all fun part =>
    match part.splitOn "}" with
    | [key, _] => !key.isEmpty && declaration.1.contains key
    | _ => false)

/-- Write a closed definition of type Reglur.Observer Model View. The view must be a record. Reducible aliases for the observer or the view are valid. Give name and sees explicitly.

At assembly, use Lean weak-head reduction. The name field must yield a string literal. A definition equal to a literal works. Do not run code such as string concatenation to compute the name. The slow field must yield true or false. It defaults to false.

For the vocabulary name, use the last component of the declaration name. For shownAs and sightings, use the exact name string. A namespace does not disambiguate equal short names.

At declare_rulebook, check for collisions only among observers selected for this model. Reject an empty display name or one containing only ASCII whitespace. Compare original names exactly, including case and surrounding spaces. Check code names and display names separately. A slow observer cannot reuse a regular observer's name. -/
@[rule "Each observer must have a distinct code name and a distinct nonblank display name."]
def observerNames (names : List (String × String)) (accepted : Bool) : Prop :=
  accepted = (decide (names.map Prod.fst).Nodup && decide (names.map Prod.snd).Nodup &&
    names.all fun pair => !pair.2.trimAscii.isEmpty)

run_meta do
  Lean.addDocStringCore ``mayOmit ("Preserve ordinary Lean function defaults on generated steps and Action constructors. This includes defaults that use earlier step inputs or a tactic. Lean supplies omitted defaults at the call. Defaults do not make JSON keys optional.\n\n" ++
    "A request is a structure without parameters. Each field supplies a required step input even if it has a structure default. Register the request before its handler. At the handler attribute, require two explicit leading parameters. The model comes first, followed by the tagged request itself without a default. Either binder may be anonymous. Reject an unrelated request, a second handler or a handler that also carries a step tag.\n\n" ++
    "At declare_actions, reject a missing handler or extra handler parameters. Require a result of type Reglur.Outcome for the same model. Keep generated step names distinct and free in the assembly namespace.\n\n" ++
    "In Bakery, `sell` requires both `boxes` and `size`. Change the `restock` binders to (whole : Nat) (sliced : Nat := whole + 1). Calling `restock (whole := 1)` then sends `whole 1` and `sliced 2`. Both forms return 9. The setup title reads `setup: stock 12 loaves`. The sale title repeats the box count.\n\n```lean\n" ++
    (include_str "../cleanroom/declarations/Bakery.lean").trimAscii.toString ++ "\n```")

structure Declarations where
  model : String
  steps : List String
  observers : List (String × String)
  scenarios : List (String × String)

/-- declare_actions gathers visible steps for models that Reglur has yet to assemble. Require at least one step. All steps must share one model and common response and announcement types.

Reglur generates Action with one case per step. It also generates perform, Scenario, one callable step per case and Model.fresh. Unless declare_actions starting from specifies another value, use the model's field defaults. For calls with several inputs, use named arguments. Lean also accepts positional arguments in declaration order.

Fix the action order at declare_actions. Even when a request and its handler come from different files, use the request's position. Preserve this order in the vocabulary and catalog even when another import path reaches a step earlier.

In Harbor, importing Review first reaches Return before Sailing. The constructors remain in the order depart, arrive. -/
@[rule "Step names must be unique. Action must preserve declaration order."]
def actionCases (input : Declarations) (cases : List String) : Prop :=
  cases.Nodup ∧ cases = input.steps

/-- If the current namespace declares actions, declare_rulebook "Title" selects them. Otherwise, it selects the only declared set. Reject ambiguity. Derive missing ToJson instances at the boundary. The optional where block supplies laws, participants, processes, processDepth, processBudget, fieldFormats, pickAction, randomScenarios, shortest and longest. Later declarations do not enter an assembled rulebook.

At this point, gather observers and scenarios that use the rulebook's model, even from other namespaces. A scenario outside the rulebook has no chapter. An illustration must target a requirement inside the rulebook. Importing an unrelated assembled model with identically named steps or observers does not add them.

In Harbor, importing Arrivals before Departures reverses the two scripts without changing the action vocabulary.

The result is rulebook : Reglur.Rulebook Model Action Response Notice. You can read these values without running a driver:

- The catalog is a JSON array encoded as a String.
- The vocabulary has type Option String. When Reglur generates the vocabulary, it contains the complete driver file.
- Each entry in chapters contains name, title, description, parent and references. Use qualified Lean names for identity.
- The examples have type Except String (List Lean.Json). -/
@[rule "Reglur must gather visible observers and scenarios for this model in declaration order."]
def gather (input : Declarations) (members : List String × List String) : Prop :=
  members.1 = (input.observers.filter (·.2 == input.model)).map Prod.fst ∧
  members.2 = (input.scenarios.filter (·.2 == input.model)).map Prod.fst

/-- A definition with @[rule "Title"] takes an input and a possible answer and returns Prop. A definition with @[invariant "Title"] takes one view. A definition with @[transition "Title"] takes two views of the same type. Use fixed types and nonempty titles. Different declarations may share a title. Both rules_for% [names] and laws_for% observer [names] require decidable bodies.

Rules may share parameters declared with Lean's `variable` command. Check the resulting definition. Lean includes the variables it uses in declaration order. Declare the input before the answer. If a rule ignores one of them, write both parameters on that definition instead.

rules_for% constructs Reglur.Rules Input Answer. Its requirements list contains one record per selected rule in order. Store the qualified Lean name as name, the declared title as title and the decision function as permits. Preserve the two original binders. Apply decide to the body of the rule. When a reader expands a selected set, the conditions and their field references remain visible.

Rules.permits accepts a pair exactly when every member permits it. Separate selections can contribute the same check to a combined list.

Both selections require at least one identifier. For laws_for%, first elaborate the observer expression without an expected type. It must have type Reglur.Observer Model View. The observer needs no registration.

Visit identifiers from left to right. Resolve each name. Check its annotation. Then reject a repeated identity even if the spelling differs. For a law, check its view against the observer before seeking a decision.

Unfold the selected declaration once at its binders. At the selection site, infer Decidable for that body rather than for the named proposition. Do not silently use classical logic. Report a missing decision at the selected identifier.

After finding a decision for a law, require Lean.FromJson for the view. Report a missing decoder at the selected law identifier. After finding a decision for a rule, require the same input and answer types as the first selected rule. Compare types by definitional equality. An unselected proposition needs no decision procedure and remains available to proofs. -/
@[invariant "Each selection must identify declarations by name. It must not include the same declaration twice."]
def selection (names : List Lean.Name) : Prop := names.Nodup

inductive AccessPath where
  | ordinary | protectedName | explicitName | hidden
deriving DecidableEq

structure Candidate where
  declaration : Lean.Name
  path : AccessPath := .ordinary

structure RequirementLookup where
  enclosing : List (List Candidate)
  opened : List Candidate
  root : List Candidate

inductive NameResolution where
  | unknown | ambiguous | selected (declaration : Lean.Name)
deriving DecidableEq

def visibleNames (paths : List Candidate) : List Lean.Name :=
  paths.filterMap fun c => match c.path with
    | .ordinary | .explicitName => some c.declaration
    | .protectedName | .hidden => none

def candidates (scope : RequirementLookup) : List Lean.Name :=
  let localMatches := (scope.enclosing.map visibleNames).find? (!·.isEmpty)
  (localMatches.getD (visibleNames (scope.opened ++ scope.root))).eraseDups

def resolveRequirement (scope : RequirementLookup) : NameResolution :=
  match candidates scope with
    | [] => .unknown
    | [name] => .selected name
    | _ => .ambiguous

@[rule "Before checking role or type, Reglur must resolve each requirement to one global declaration."]
def requirementName (scope : RequirementLookup) (result : NameResolution) : Prop :=
  result = resolveRequirement scope

run_meta do
  Lean.addDocStringCore ``requirementName ("For each identifier in rules_for% and laws_for%, use Lean global constant resolution without overloading (Lean.resolveGlobalConstNoOverload). Local binders are not candidates. For ordinary unqualified identifiers, inspect non-root enclosing namespaces from innermost outwards. Stop at the first namespace with visible matches, including exported aliases. Otherwise, combine opened names and root-level matches. Neither opening order nor a selective open breaks a tie.\n\n" ++
    "Use the names visible at the selection site. A plain open omits protected declarations. An explicit open of a protected name can bring it into scope. Hiding removes only that route. Renaming gives a new spelling.\n\n" ++
    "Count multiple paths to the same declaration only once. An export or rename provides a path to the original qualified name. A separately defined abbrev is a new declaration. To narrow the search, use relative qualification. To start at the root, use _root_.Canopy.Forest.yieldOf.\n\n" ++
    "When no declaration matches, report an unknown constant. When several distinct declarations match, report ambiguity with the qualified alternatives. Point at that identifier. Do not filter by annotations, observer view, expected type, decision procedure or previously selected names. After a role error, do not retry an outer namespace. A second occurrence of the same declaration fails the duplicate check even if it uses an alias.\n\n" ++
    "In Canopy, after open Forest Orchard, neither yieldOf nor capacity alone identifies a requirement. Qualifying both preserves the distinct sources in the order written.\n\n```lean\n" ++
    (include_str "../cleanroom/declarations/Canopy.lean").trimAscii.toString ++ "\n```")

structure RequirementChoice where
  lookup : RequirementLookup
  eligible : Bool
  seen : List Lean.Name

inductive SelectionResult where
  | unknown | ambiguous | wrongRole | duplicate | chosen (name : Lean.Name)
deriving DecidableEq

/-- For laws, start with a well-formed observer. Finish each identifier before starting the next. A previous selection of one candidate does not resolve ambiguity.

After unique resolution, check for competing annotations. For rules_for%, require a rule. For laws_for%, require an invariant or transition. Here eligible describes that role for a declaration without conflicting annotations. Only for a chosen name, continue with view, decision and type checks. -/
@[rule "Reglur must reject an ambiguous name before checking annotations or duplicates."]
def requirementChoice (input : RequirementChoice) (result : SelectionResult) : Prop :=
  result = match resolveRequirement input.lookup with
    | .unknown => .unknown
    | .selected name =>
      if !input.eligible then .wrongRole
      else if input.seen.contains name then .duplicate
      else .chosen name
    | .ambiguous => .ambiguous

inductive RequirementKind where
  | decision | state | change
deriving DecidableEq

structure PredicateShape where
  kind : RequirementKind
  title : String
  inputs : Nat
  explicit : Bool
  fixed : Bool
  proposition : Bool
  sameViews : Bool

/-- Give a Lean definition, including an abbrev, one global requirement annotation. Reject opaque declarations, axioms and theorems. Reject an empty literal title or one containing only ASCII whitespace. Preserve surrounding spaces. A second annotation would give one declaration two catalog entries. Reject a second annotation even when it combines a rule with a transition.

Inspect the elaborated type at the attribute. Count grouped binders individually. Each binder must be explicit, including parameters from an enclosing section. Anonymous binders are valid.

Fixed types have no universe parameters. The second binder's type must not refer to the first binder, even in a default. Require Prop itself as the result. For a transition, compare the view types by Lean definitional equality. A rule can relate different types. -/
@[rule "A rule must relate an input to an answer. An invariant must take one view. A transition must relate two views of the same type."]
def predicateShape (shape : PredicateShape) (accepted : Bool) : Prop :=
  accepted = (!shape.title.trimAscii.isEmpty && shape.explicit && shape.fixed && shape.proposition &&
    shape.inputs == (if shape.kind == .state then 1 else 2) &&
    (shape.kind != .change || shape.sameViews))

end ReglurSpec.Authoring

namespace ReglurSpec.Behaviour

inductive Resolution where
  | conflict | unique (answer : String) | ambiguous
deriving DecidableEq

/-- The caller supplies Rules.resolve with a finite list. With no requirements, every alternative qualifies. Count equal answers only once.

If no offered answer qualifies, report a conflict. A conflict says nothing about unoffered alternatives. If exactly one distinct answer qualifies, return it. If several distinct answers qualify, report ambiguity. -/
@[rule "Rules.resolve must distinguish conflict, a unique answer and ambiguity."]
def resolution (permitted : List String) (result : Resolution) : Prop :=
  result = match permitted.eraseDups with
    | [] => .conflict
    | [a] => .unique a
    | _ => .ambiguous

#guard [[], ["a"], ["a","a"], ["a","b","a"]].all fun offered =>
  let actual : Resolution := match (Reglur.Rules.empty : Reglur.Rules Unit String).resolve () offered with
    | .conflict => .conflict
    | .unique a => .unique a
    | .ambiguous => .ambiguous
  letI : Decidable (resolution offered actual) := by unfold resolution; infer_instance
  decide (resolution offered actual)

structure OutsideStep where
  actions : List Lean.Json
  responses : List Lean.Json
  notices : Lean.Json
  before : List (String × Lean.Json)
  after : List (String × Lean.Json)

/-- The laws field of declare_rulebook takes an ordinary Lean term of type List Reglur.Law. Evaluate it in the author's scope. Keep order and repetitions, including across concatenated lists.

Each Law has a title, a check of type Seen → Except String (Option Bool) and a source of type Option Lean.Name. Law.ofCheck title check supplies no source. Law.fromDeclaration name law sets the source without changing the title or check. Named selections retain the qualified declaration name, even after filtering or reordering.

Rules.laws takes a reader Seen → Except String (Option (Input × Answer)). Produce one check per requirement, with its title and source. If the reader returns an error or none, propagate that result. Otherwise, test just this requirement on the pair.

For example, Reglur selects validationChecks ++ decisionChecks. On a validation step, the six validation checks read the domain. Only those that restrict the possible responses read the returned decision. The four chapter checks return none.

An applicable law returns some true or some false. If the law does not apply, it returns none. If it cannot read the step, it returns an error.

Initialise before from the fresh model's observers. For subsequent steps, use the preceding after-view, including setup. For a single action, expose the action and its response. For a concurrent group, expose no single action. Return all responses in request order.

For model-only laws, replay concurrent actions in written order. The driver may finish them in another order. -/
@[rule "Seen must expose a single action with its response or all concurrent responses in request order."]
def outside (step : OutsideStep) (seen : Reglur.Seen) : Prop :=
  step.actions.length = step.responses.length ∧
  (seen.before == step.before) ∧ (seen.after == step.after) ∧ (seen.announced == step.notices) ∧
  (if step.actions.length = 1 then
    (seen.action == step.actions.head?) ∧ (some seen.returned == step.responses.head?)
  else step.actions.length ≥ 2 ∧ seen.action.isNone ∧ (seen.returned == Lean.toJson step.responses))

instance (step : OutsideStep) (seen : Reglur.Seen) : Decidable (outside step seen) := by
  unfold outside; infer_instance

/-- Rules.onAction reads the single action and preceding observer view to select an input. For an unselected action or concurrent group, it skips the check for that input. A selected action supplies an Effect with the actual response and resulting view. A missing required view is a read error. -/
@[rule "Reglur must accept an input and proposed effect exactly when every selected requirement permits that pair."]
def allSelected (requirements : List Bool) (permitted : Bool) : Prop :=
  permitted = true ↔ ∀ result ∈ requirements, result = true

inductive Ending (Reason Response : Type) where
  | refuse (reason : Reason)
  | handBack (response : Response)

structure Completion where
  Model : Type
  Response : Type
  Reason : Type
  Notice : Type
  before : Model
  current : Model
  refused : Reason → Response
  ending : Ending Reason Response
  notices : List Notice
  wheneverNotices : List Notice
  result : Reglur.Outcome Model Response Notice

@[invariant "At the first applicable refusal, the action must roll back."]
def rollback (action : Completion) : Prop :=
  ∀ reason, action.ending = .refuse reason →
    action.result.returned = action.refused reason ∧
    action.result.model = action.before ∧ action.result.announced = []

@[invariant "At the first applicable hand back, the action must keep its changes."]
def success (action : Completion) : Prop :=
  ∀ response, action.ending = .handBack response →
    action.result.returned = response ∧ action.result.model = action.current ∧
    action.result.announced = action.notices ++ action.wheneverNotices

structure BlockNames where
  model : String
  groups : List (List String)

@[rule "Reglur must read grouped inputs from left to right. Input names must differ from the model name and before."]
def blockInputs (names : BlockNames) (accepted : Option (List String)) : Prop :=
  let ordered := names.groups.flatten
  accepted = if ("before" :: names.model :: ordered).Nodup then some ordered else none

inductive BlockCommand where
  | header | clause | action | lean | close | fileEnd
deriving DecidableEq

structure BlockPosition where
  owner : Option String
  hasActions : Bool
  currentNamespace : String
  command : BlockCommand

inductive BlockIssue where
  | nested | outside | wrongNamespace | lateClause | empty | unclosed
deriving DecidableEq

/-- A file may have at most one open rules block. The qualified namespace at rules for owns the block. Ordinary Lean commands neither open nor close a block. You may enter a section or namespace. For whenever, action and end rules, return to the owning namespace. Closing and reopening the same namespace is sufficient.

Report a nested header at rules for. Report a misplaced clause, action or closing command at that command. Check ownership before clause order or an empty block. Each block must contain at least one action. At the end of the file, report a missing end rules at the header.

After a successful close, another block may start. In the same namespace, Lean still checks Action and perform for duplicate names. -/
@[rule "Clauses, actions and end rules must appear in the namespace that opened the block."]
def blockCommand (p : BlockPosition) (issue : Option BlockIssue) : Prop :=
  issue = match p.command with
    | .lean => none
    | .header => if p.owner.isSome then some .nested else none
    | .fileEnd => if p.owner.isSome then some .unclosed else none
    | command =>
      if p.owner.isNone then some .outside
      else if p.owner != some p.currentNamespace then some .wrongNamespace
      else if command == .clause && p.hasActions then some .lateClause
      else if command == .close && !p.hasActions then some .empty
      else none

inductive BlockTerm where
  | namedCases | ordinaryDefinition | clause | actionBody | actionInput | model | dispatch

inductive BlockScope where
  | header | ownCommand | eachAction | close
deriving DecidableEq

@[rule "Reglur must define each action immediately. It must generate Action and perform only at end rules."]
def blockScopes (term : BlockTerm) (scopes : List BlockScope) : Prop :=
  scopes = match term with
    | .namedCases => [.header]
    | .ordinaryDefinition | .actionBody => [.ownCommand]
    | .clause => [.eachAction]
    | .actionInput => [.ownCommand, .close]
    | .model => [.eachAction, .close]
    | .dispatch => [.close]

structure InputScope where
  atAction : Bool
  atClose : Bool

/-- Use the same input type expression for the function and constructor. If Litres needs a temporary open at the action, qualify Litres or keep the open through end rules.

Generate the action function and Action without Lean's autoImplicit option. Report an unresolved name at the original type. Do not introduce a new parameter for it. Ordinary Lean declarations keep the author's options. -/
@[rule "Each input type must be available at its action and at end rules."]
def inputScope (scope : InputScope) (firstMissing : Option BlockScope) : Prop :=
  firstMissing = if !scope.atAction then some .ownCommand
    else if !scope.atClose then some .close else none

inductive ActionProgress where
  | noSteps | unfinished | ended

inductive CommandBoundary where
  | needStep | needEnding | nextCommand
deriving DecidableEq

/-- An action takes one or more indented steps. Even with the same indentation, a Lean command cannot count as a step. If no step precedes the command, report an expected step at the end of the action header. If the steps lack an unconditional ending, report the missing ending at the action.

After the ending, a Lean command stands on its own. Any further action step is unreachable. Ordinary Lean expressions within a step may use local declarations. -/
@[rule "A Lean command may follow a complete action. It must not interrupt the action's steps."]
def commandBoundary (progress : ActionProgress) (result : CommandBoundary) : Prop :=
  result = match progress with
    | .noSteps => .needStep
    | .unfinished => .needEnding
    | .ended => .nextCommand

inductive OnMismatch where
  | refuse | handBack | other
deriving DecidableEq

/-- In a block, let name := value binds a local for the remaining steps. For a pattern, use Lean matching. Without else, require an exhaustive match. With else, write exactly one unconditional refuse or hand back. Reject a conditional ending, announcement or assignment at that alternative. The success path still needs its own ending.

Check action inputs before steps. Check steps in source order. After an unconditional ending, report the first unreachable step at that step. Report a missing ending or incomplete match at the action.

On a mismatch, skip all subsequent steps. Evaluate the alternative in the scope before the pattern, with the tentative model and notices. Refusal rolls back the action. A hand back finishes successfully, including whenever notices. A successful match makes its bindings visible only to subsequent steps. -/
@[rule "A pattern must cover every case or give an unconditional ending for a mismatch."]
def patternEnding (pattern : Bool × Option OnMismatch) (valid : Bool) : Prop :=
  valid = match pattern.2 with
    | none => pattern.1
    | some .other => false
    | some _ => true

open Lean in
run_meta do
  addDocStringCore ``blockScopes ("The header, each whenever, each action and end rules are separate Lean commands. You may interleave ordinary definitions, proofs, opens and other commands. They keep their usual scope after end rules. A helper can use an earlier action but not a later one. It does not inherit action inputs, before, the current model binding or the automatic constructor opens. A doc comment on an action documents its function. A doc comment on end rules documents Action.\n\n" ++
    "At the header, resolve simple response and notice type names for constructor opens. Check the form of each whenever immediately. At each action, elaborate the clause's condition and notices in that action's Lean scope. Exclude action inputs and locals. An open limited to one action does not extend to the next.\n\n" ++
    "Keep model and input types available at end rules. The generated declarations use those type expressions again. Generate constructors in action order, ignoring intervening commands.\n\n" ++
    "CanalGate declares capacity after the clause but before both actions. Before the declaration of preview, a proof and a helper can already use fill. Starting at six litres, fill 1 announces rose then full. Starting at six, preview returns eight, keeps six and announces nothing.\n\n```lean\n" ++
    (include_str "../cleanroom/CanalGate.lean").trimAscii.toString ++ "\n```")
  addDocStringCore ``blockInputs ("Write (small large : Nat) for two explicit inputs of the same type. Use the same names, types and order on the action function and Action constructor. Reject a repeated input at its second occurrence. The action name may also be an input. Use ordinary Lean identifiers, including quoted names. Generated bookkeeping must not capture user names.\n\n" ++
    "Reserve before for the entry model. The name following rules for denotes the current model. Reject before as the model name. Neither name may appear as a bare identifier in a block let pattern. This restriction does not extend into ordinary Lean expressions. Assign the whole current model or a field path rooted at its name. Reject any other assignment at its target.\n\n" ++
    "For named response and notice types, actions can use their constructors without qualification. This also applies to constructors of the named reason type that refused takes. Lean resolves ambiguous names.\n\n" ++
    "Each whenever may contain several announce lines, each with its own optional if. Evaluate these in the block scope with before and the final model. Action inputs and locals cannot change their meaning.\n\n" ++
    "In Sorting, a missing label returns the tentative attempt number but restores the entry model. To keep the attempt and its inspection notice, replace else refuse .missing belt.attempts with else hand back .packed belt.packed. Renaming an input to minimum does not change the threshold of two.\n\n```lean\n" ++
    (include_str "../cleanroom/Sorting.lean").trimAscii.toString ++ "\n```")
  addDocStringCore ``rollback ("Import Reglur.Syntax explicitly. Open with rules for m : Model, handing back Response, announcing Notice. Write at least one action. Follow each action name with zero or more (input : Type) binders. No colon follows the header. Indent the steps. Close with end rules.\n\n" ++
    "Evaluate steps in order. The name before denotes the entry model. A let step binds a value. The assignment m.field := value updates the model that later steps see. Write refuse reason if condition or let pattern := value else refuse reason.\n\n" ++
    "At the first true refusal condition or failed match with a refusal, evaluate the reason using the tentative changes. Restore the entry model. Discard all announcements. Return .refused reason rather than the reason itself. If an action uses refusal, the response type must provide this constructor. Ordinary Lean functions have no automatic rollback.\n\n" ++
    "In Pantry, a shortage uses the tentative reservation to calculate the missing quantity. Neither the reservation nor its notices survive.\n\n```lean\n" ++
    (include_str "../cleanroom/Pantry.lean").trimAscii.toString ++ "\n```")
  addDocStringCore ``success ("Write announce notice or hand back response, optionally followed by if condition. A false condition skips only that step. End each action with an unconditional hand back or refuse. Reject steps after either unconditional ending. Each announcement uses the values at its own step.\n\n" ++
    "At the first applicable hand back, return its response with the current model. Write whenever condition, announce notice clauses before the actions. On success, evaluate these clauses in declaration order against the entry and final models. Append their notices after the action notices. Keep repeated notices.\n\n" ++
    "Each action defines a function taking the model first, then its inputs in declaration order. Generate Action with one constructor per action. Derive Repr, DecidableEq and Inhabited. The perform function takes the model and an Action and returns the same Reglur.Outcome as the action function. This block does not declare Scenario.\n\n" ++
    "In Press, using the last sheet completes printing early. The two matching clauses still add notices. A failed refill restores the pause setting.\n\n```lean\n" ++
    (include_str "../cleanroom/Press.lean").trimAscii.toString ++ "\n```")

end ReglurSpec.Behaviour

namespace ReglurSpec.Recording

structure ScenarioDeclaration where
  title : Option String
  closedScenarioUnit : Bool

@[rule "A scenario must have a literal title. Its definition must have type Scenario Unit with no remaining arguments."]
def scenarioShape (declaration : ScenarioDeclaration) (wellFormed : Bool) : Prop :=
  wellFormed = (declaration.title.isSome && declaration.closedScenarioUnit)

inductive ScenarioHelper where
  | quickly | times | together | see | returned | announced | fail
  | expectThat | expectEqual | verify | check | checkEqual
deriving DecidableEq

def helperArguments (helper : ScenarioHelper) : List String :=
  let context := ["Model", "Action", "Returned", "Announced"]
  match helper with
  | .quickly => context ++ ["α", "steps"]
  | .times => context ++ ["α", "count", "steps"]
  | .together => context ++ ["steps"]
  | .see => context ++ ["View", "observer"]
  | .returned | .announced => context
  | .fail => context ++ ["α", "message"]
  | .expectThat => context ++ ["condition", "otherwise"]
  | .expectEqual => context ++ ["α", "actual", "expected"]
  | .verify => context ++ ["verdict"]
  | .check => ["what", "holds"]
  | .checkEqual => ["α", "what", "actual", "expected"]

/-- In Reglur.Scenario, the first four type arguments of a scenario operation are implicit. So are α (the result or compared type) and View. Ordinary Lean named arguments can supply them. Use the exact names, including case. For example, times (α := Nat) 2 reading is valid. For an unknown name such as amount in times (amount := 2) reading, Lean points to the opening parenthesis.

Two pure helpers return Option String for verify:

- check (what : String) (holds : Bool)
- checkEqual (what : String) (actual expected : α)

On success, both return none. On failure, both return some what. The checkEqual helper appends the usual labelled values. It requires Repr α and Decidable (actual = expected), not BEq α. -/
@[rule "Scenario helpers must accept named arguments for their declared inputs and implicit types."]
def helperArgument (input : ScenarioHelper × String) (accepted : Bool) : Prop :=
  accepted = (helperArguments input.1).contains input.2

inductive ScenarioStage where
  | bodyError | helper | wrongSignature | record
deriving DecidableEq

structure ScenarioBody where
  wellTyped : Bool
  tagged : Bool
  closedScenarioUnit : Bool

structure LocalDefinition where
  name : String
  references : List String
  recovered : Bool

def affectedDefinitions (definitions : List LocalDefinition) : List String := Id.run do
  let mut affected := (definitions.filter (·.recovered)).map (·.name)
  for _ in definitions do
    for d in definitions do
      if !affected.contains d.name && d.references.any affected.contains then
        affected := d.name :: affected
  return affected

/-- Identify definitions in this module by qualified name. If Lean inserted a synthetic placeholder for a body error, mark the definition as recovered. Include all references in the body, even in a branch that would not execute. Recursion alone is not an error. A body error does not block unrelated scenarios. -/
@[rule "After a body error, Reglur must not record any scenario that depends on the faulty definition."]
def blockedByBody (input : List LocalDefinition × String) (blocked : Bool) : Prop :=
  blocked = (affectedDefinitions input.1).contains input.2

@[rule "Before recording a scenario, Reglur must check its entire body, tag and signature."]
def scenarioStage (body : ScenarioBody) (stage : ScenarioStage) : Prop :=
  stage = if !body.wellTyped then .bodyError else if !body.tagged then .helper
    else if !body.closedScenarioUnit then .wrongSignature else .record

run_meta do
  Lean.addDocStringCore ``scenarioStage ("Elaborate every helper as an ordinary Lean definition, even if no scenario calls it. Even at count zero, type-check the repeated body. Type-check statements after a failing condition. Run an untagged helper only when a caller invokes it. A well-typed helper can contain a failing expectation, a read before any step or an empty group. In a do block, let n := ← returned is a read, just like let n ← returned.\n\n" ++
    "Keep Lean's body diagnostics. Follow references through helper calls within this module. Check the scenario and its local dependencies for synthetic placeholders that Lean inserted during error recovery. If any contain such a placeholder, skip both evaluation and registration of that scenario. Do not add a failure at the attribute or a secondary cannot-evaluate error. Check unrelated declarations independently.\n\n" ++
    "An explicit sorry does not count as error recovery. In that case, reject an unevaluable scenario at its attribute.\n\n" ++
    "In Tide, try these changes separately:\n\n- Replace times 2 reading with together reading. Lean reports the error at reading because the group requires Scenario Unit.\n- Replace times 2 reading with times 0 42. Lean reports the error at 42 because it needs OfNat for the expected scenario type.\n- Replace checkLevel 2 with checkLevel 3. After two steps, Reglur reports a scenario failure at the attribute.\n\n```lean\n" ++
    (include_str "../cleanroom/scenarios/Tide.lean").trimAscii.toString ++ "\n```")

structure EqualitySupport where
  decidable : Bool
  boolean : Bool
  printable : Bool

/-- A direct equality requires Decidable. Without a printer, Reglur still checks the equality but omits the values. The explicit Boolean helper expectEqual requires BEq and Repr. The pure equality helper checkEqual requires Decidable and Repr. Both helpers print values on failure. -/
@[rule "Reglur must require the comparison and printing capabilities of the chosen equality check."]
def equalityChecks (support : EqualitySupport) (available : Bool × Bool × Bool) : Prop :=
  let expectEquality := support.decidable
  let expectEqual := support.boolean && support.printable
  let checkEqual := support.decidable && support.printable
  available = (expectEquality, expectEqual, checkEqual)

inductive ConditionSite where
  | argument | expectation | helper
deriving DecidableEq

inductive ConditionProblem where
  | operand | notProposition | undecidable

inductive ConditionForm where
  | «expect» | expectThat
deriving DecidableEq

/-- Elaborate expect p as decide (p). Locate the call at expect. Retain the source positions of nested expressions and lifted reads. If a direct equality cannot supply printable values, discard the printing attempt. Elaborate the ordinary decision. Do not report errors from the printing attempt.

In Tide, the error location depends on the condition:

- Both expect "high" and expect (← see gauge) fail at expect. Neither condition is a proposition or Boolean.
- In expect (← returned) = "high", Lean points at the string because it expects a Nat.
- In expect 2 = "two", Lean infers String and needs OfNat String 2 at the numeral.

For an explicit expectThat call, report a non-proposition at the argument. For a missing Decidable instance, point at expect or the explicit expectThat call. An explicit expectEqual call requires BEq and Repr at that call. Preserve Lean's first cause and position. Generated names, hints and subsequent recovery diagnostics need not match. -/
@[rule "Reglur must identify the invalid operand. If the whole expect condition is undecidable, Reglur must point at expect."]
def conditionLocation (input : ConditionForm × ConditionProblem) (site : ConditionSite) : Prop :=
  let (form, problem) := input
  site = match problem with
    | .operand => .argument
    | .notProposition => if form == .«expect» then .expectation else .argument
    | .undecidable => if form == .«expect» then .expectation else .helper

structure Expectation where
  title : String
  completed : Nat
  file : String
  source : String
  line : Nat
  holds : Bool
  directEquality : Bool
  equalityValues : Option (String × String)

structure Failure where
  title : String
  completed : Nat
  file : String
  line : Nat
  condition : String
  values : Option (String × String)
deriving DecidableEq

@[rule "Reglur must report the first failed condition with its source line. For printable direct equalities, it must show both values."]
def diagnostic (input : Expectation) (error : Option Failure) : Prop :=
  error = if input.holds then none else
    some ⟨input.title, input.completed, input.file, input.line, input.source,
      if input.directEquality then input.equalityValues else none⟩

inductive Comparison where
  | proposition | directEquality | boolean | explicitHelper
deriving DecidableEq

structure ComparisonInput where
  form : Comparison
  equal : Bool
  booleanEqual : Bool
  printable : Bool

/-- In a do block, expect takes a decidable Lean condition. Elaborate the whole condition with Lean's usual inference. This includes coercions, overloaded literals, empty lists and constructor notation on either side.

Use the same decision with or without Repr. A custom BEq cannot change the truth of a = b. For a Boolean condition such as a == b, check that the Boolean is true. Parentheses around the entire equality suppress the extra diagnostic without changing the decision.

The explicit helper expectEqual actual expected requires BEq and Repr and uses ==. On failure, it gives these two lines without a source location:

```text
expected VALUE
but the rules give VALUE
``` -/
@[rule "Reglur must decide equality as written. Printing the values must not change the result."]
def comparison (input : ComparisonInput) (holdsAndShowsValues : Bool × Bool) : Prop :=
  let holds := match input.form with
    | .boolean | .explicitHelper => input.booleanEqual
    | _ => input.equal
  holdsAndShowsValues = (holds, !holds && input.printable &&
    (input.form == .directEquality || input.form == .explicitHelper))

structure PathFailure where
  completed : Nat
  message : String
  orders : List (List Nat)
  assertion : Bool

@[rule "Reglur must count a completed concurrent group as one step. It must show the orders leading to a failed assertion."]
def pathMessage (failure : PathFailure) (text : String) : Prop :=
  let orders := failure.orders.map fun order => String.intercalate ", " (order.map toString)
  let suffix := if failure.assertion && !orders.isEmpty then
    "\n  when the steps taken together happen in the order " ++ String.intercalate "; then " orders
    else ""
  text = s!"after {failure.completed} steps: {failure.message}{suffix}"

run_meta do
  Lean.addDocStringCore ``pathMessage ("Open Reglur.Scenario. For the generated Scenario type, write ordinary Lean helpers with parameters and any result X. Only a tagged scenario must return Unit.\n\n" ++
    "- quickly (steps : Scenario X) : Scenario X preserves the result.\n- times (count : Nat) (steps : Scenario X) : Scenario Unit discards each result.\n- together (steps : Scenario Unit) : Scenario Unit needs BEq on the model.\n- see observer returns Scenario View.\n- returned returns Scenario Response.\n- announced returns Scenario (List Notice).\n\n" ++
    "A stand-alone step takes the Unit result. An unconstrained binding, even let _ ← step, asks for the response. When gathering a step inside a generic helper, specify Scenario Unit for that step.\n\n" ++
    "These helpers can report failures:\n\n- fail (message : String) : Scenario X stops with that message.\n- expectThat (condition : Prop) [Decidable condition] (otherwise : String := \"what was expected does not hold\") : Scenario Unit fails with otherwise when false.\n- verify (verdict : Option String) : Scenario Unit fails on some message.\n- expectEqual (actual expected : X) : Scenario Unit uses the comparison described above.\n\n" ++
    "For these failures and failed expect conditions, append the orders of completed groups. For structural errors and unavailable reads, omit those orders.\n\n" ++
    "At the scenario attribute, run from the fresh model. Stop at the first failing path. Number positions from one. Search depth first, trying the last remaining position first. Within each group, visit each pair of model and remaining positions once. When all remaining actions preserve the model, append their positions in original order.\n\n" ++
    "Keep the first order for each distinct final model. Run the continuation in order of discovery. For several groups, retain the order for each. Only after every path succeeds, check for divergent scripts. Compare both observation modes and requests. Count the steps on the first path.\n\n" ++
    "For invalid groups, use the applicable message:\n\n```text\n`together` cannot be used inside `together`\nrun fixtures separately, outside `together`\ninside `together` a step cannot be asked what it handed back: that depends on which step came first\n`together` needs at least two steps\n```\n\n" ++
    "If the search exceeds its limit, report:\n\n```text\nthe steps taken together can leave more different models on the way than can be looked at: take fewer together, or steps that get in each other's way\n```\n\n" ++
    "For an unavailable response, use the applicable message:\n\n```text\nnothing has been done yet, so nothing was handed back\nthe latest steps were taken together, so no one thing was handed back\n```\n\n" ++
    "For announced, replace handed back with announced. If scripts differ, report:\n\n```text\nwhat this scenario does after `together` depends on which step came first, so there is no one list of steps to replay\n```\n\n" ++
    "In Beacon, race first tries 2, 1, leaving green. Then 1, 2 leaves red. Replacing the last expectation with expect colour = .red fails after 3 steps in order 2, 1. Calling light colour instead would make the script depend on the order.\n\n```lean\n" ++
    (include_str "../cleanroom/scenarios/Beacon.lean").trimAscii.toString ++ "\n```")
  Lean.addDocStringCore ``scenarioShape ("After declare_actions, write @[scenario \"Title\"] on a definition. Preserve the literal exactly, including empty or whitespace-only titles. For example, @[scenario \"\"] is valid. For @[scenario], report the missing string literal at the closing bracket.\n\n" ++
    "An abbreviation for Scenario Unit is valid. For a parameter, another result type or an unrelated definition, report this error at the attribute:\n\n```text\n`@[scenario]` goes on a definition of type `Scenario Unit`\n```\n\n" ++
    "At declaration time, before declare_rulebook, check the body from a fresh model. Keep successful scenarios in declaration order, even when titles repeat or no actions occur.\n\nMill records two, five, zero and one steps respectively. Only the first three steps of the second script skip slow observations.\n\n```lean\n" ++
    (include_str "../cleanroom/scenarios/Mill.lean").trimAscii.toString ++ "\n```")
  Lean.addDocStringCore ``diagnostic ("The expect command introduces no names. Stop at the first failure. Point the compiler error at the scenario attribute. Give the title and the number of completed steps, including earlier iterations.\n\n" ++
    "For a failed condition, give the file and the one-based line number of expect. Show the original condition, including line breaks and embedded reads. If returned or announced precedes the first step, the read fails first. Distinguish a missing response from a missing announcement. Report zero steps.\n\n" ++
    "Only an outermost actual = expected with Repr for the compared type adds values. Label the right value expected. Label the left value the rules give. Use Lean representations, including quotes on strings. Without Repr, still check the equality. For parentheses around the entire equality, Boolean == or compound conditions, omit the value pair.\n\n" ++
    "Insert these invalid declarations before end Mill. For Wrong amount, the message starts as follows:\n\n```text\nthe rules do not meet the scenario \"Wrong amount\"\nafter 2 steps: FILE:LINE: expect (← returned) = 6\n  expected:       6\n  the rules give: 5\n```\n\n" ++
    "Use the same labels for a single step. The loop fails on its third grind. The scenario expects 3, but the model returns 2. Check each later declaration independently.\n\n```lean\n" ++
    (include_str "../cleanroom/scenarios/Invalid.lean.inc").trimAscii.toString ++ "\n```")

structure Context where
  steps : List Step
  quick : Bool
  gathering : Bool

/-- @[scenario "Title"] defines a Scenario Unit. A step alone discards its response. To use the response, bind it with let result ← step. The helpers returned and announced read the latest step only if it contains one action. The call see observer reads the current model even before the first step. Reads and expect do not add steps.

For each (title, body) in book.scenarios, evaluate body book.perform { model := book.start }. On success, each pair contains the scenario result and a recording with an array of steps. A Step contains actions in request order and a thorough flag.

Keep the corresponding (title, result) in book.recorded, including failures. The scripts list contains the successful recordings followed by generated scripts. Each script has a name and a list of steps. -/
@[rule "Before the first step or immediately after together, returned and announced must fail."]
def latest (context : Context) (available : Bool) : Prop :=
  available = context.steps.getLast?.any (fun step => step.requests.length == 1)

/-- The call times n repeats a block sequentially exactly n times, ignoring its result. The quickly helper skips slow driver observations. On exit, it restores the enclosing mode. A failing expect stops recording with the completed step count and any concurrent order that led to the failure. -/
@[rule "Unless it is collecting a concurrent group, Reglur must record each action immediately."]
def append (input : Context × Request) (recorded : List Step) : Prop :=
  recorded = if input.1.gathering then input.1.steps
    else input.1.steps ++ [⟨[input.2], !input.1.quick⟩]

end ReglurSpec.Recording

namespace ReglurSpec.Execution.Concurrency

structure Group where
  actions : Nat
  nested : Bool
  asksForResponse : Bool
  containsSetup : Bool

/-- Gather actions without executing them until the group closes. Inside the group, see, returned and announced still read the state on entry. Each action must discard its own response. For repetition, write times 12 (readDigit : Scenario Unit). Otherwise, Lean may infer a response that times would later discard. The enclosing quickly mode at entry determines whether the whole group is thorough.

During declaration, reject a nested group on entry. At each gathered step, reject setup before checking whether the caller asks for a response. An expectation may fail during collection, before the group counts as a step. Only after the body succeeds, check for at least two actions. Then check the search limit.

After the group, returned and announced fail until a single step completes. Distinguish this failure from a read before the first action. -/
@[rule "A together block must contain at least two actions. It must not include setup, nested groups or requests for action results."]
def admissible (group : Group) (allowed : Bool) : Prop :=
  allowed = (group.actions ≥ 2 && !group.nested && !group.asksForResponse && !group.containsSetup)

/-- During recording, count each distinct pair of model and remaining request positions once. Include the initial and completed pairs. If every remaining action preserves the current model, finish that branch without counting more pairs.

Twelve reads of an unchanged board need one pair. Twelve increments need 4096 pairs, one for each subset of positions, even though the requests are identical. -/
@[rule "If recording from one starting model needs more than 3000 configurations, Reglur must reject the group."]
def recordable (configurations : Nat) (withinLimit : Bool) : Prop :=
  withinLimit = decide (configurations ≤ 3000)

/-- During replay, count only unfinished configurations that still match the response and announcement prefix. Distinguish configurations by model, remaining positions, handle bindings and number of announcements so far.

If every remaining action preserves the model and announces nothing, compare responses in request order without further branching. Start a separate count for each incoming possibility. Merge the final possibilities by model and bindings across all searches.

If a count exceeds its limit, interrupt the run. Exceeding a limit does not establish a difference between the expected response and the actual response. -/
@[rule "Reglur must allow up to 3000 configurations per replay search and 2000 distinct possibilities after each step."]
def replayable (counts : List Nat × Nat) (withinLimit : Bool) : Prop :=
  withinLimit = true ↔ (∀ n ∈ counts.1, n ≤ 3000) ∧ counts.2 ≤ 2000

/-- Even if the underlying models are equal, keep distinct handle bindings. A later observation may distinguish them. If the alternatives produce different requests, send nothing for that step. End the run with status 2.

If a readable report leaves no possible order, report a disagreement with status 1. -/
@[rule "Before Reglur contacts the driver for a step, all surviving alternatives must agree on one translated request."]
def unambiguous (requests : List String) (request : String) : Prop :=
  requests ≠ [] ∧ ∀ candidate ∈ requests, candidate = request

end ReglurSpec.Execution.Concurrency

namespace ReglurSpec.Execution.Identity
open Lean Reglur

structure Allocation where
  known : List Binding
  offered : Binding

/-- For a key that the system under test allocates, write Reglur.Handle "locker". Use a natural number such as 1 in the model. Never send that number to the driver as a key. Even inside a list or record, match each occurrence against a JSON string.

A name conflict rules out this particular order. Other orders may still work. A different kind of handle may use the same text. -/
@[rule "Reglur must accept a name exactly when it preserves existing bindings and distinguishes handles of the same kind."]
def allocation (input : Allocation) (allowed : Bool) : Prop :=
  allowed = true ↔ distinct (input.offered :: input.known)

/-- For text the author chooses, write Reglur.OwnName "member". With run abc123-002, ⟨"Jo"⟩ becomes Jo-abc123-002. Even when reusing the driver process, reset all handle bindings at the start of each script. -/
@[rule "However the preceding script ended, Reglur must start each script without handle bindings."]
def reset (_previous : List Binding) (initial : List Binding) : Prop :=
  initial = []

/-- For each unbound handle, find the first string at its position. Search responses first, then notices, then observer views. Descend by object key and array position.

Never reassign a binding. Within a kind, never reuse another handle's name. Start a fresh binding set for each script.

For a bound handle, use the name from the system under test. For an unbound handle, send ?kind-index as an ordinary unknown name. -/
@[rule "Reglur must translate each handle to its bound name or, without a binding, to ?kind-index."]
def translated (input : Names × String × Nat) (sent : String) : Prop :=
  sent = (input.1.lookup input.2).getD s!"?{input.2.1}-{input.2.2}"

/-- Apply the same substitution recursively to requests and expected outcomes. Do not add a suffix to ordinary String fields. Without a run identifier, reports show the author's original text. -/
@[rule "With a nonempty run identifier, Reglur must append a hyphen and that identifier to each own name."]
def own (input : String × String) (sent : String) : Prop :=
  sent = if input.2.isEmpty then input.1 else s!"{input.1}-{input.2}"

#guard ["","k7f3q2-014"].all fun run =>
  let actual := markOwnNames run (toJson (⟨"Jane"⟩ : OwnName "customer"))
  let sent := actual.getStr?.toOption.getD ""
  letI : Decidable (own ("Jane",run) sent) := by unfold own; infer_instance
  decide (own ("Jane",run) sent)

#guard [1,2].all fun index =>
  let expected := toJson (⟨index⟩ : Handle "booking")
  let names := Names.learn [] (toJson (1 : Handle "booking")) (.str "b-17")
  let sent := (names.fill Names.neverNamed expected).getStr?.toOption.getD ""
  letI : Decidable (translated (names,"booking",index) sent) := by unfold translated; infer_instance
  decide (translated (names,"booking",index) sent)

end ReglurSpec.Execution.Identity
