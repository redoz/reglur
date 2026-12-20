import ReglurSpec.Execution
import ReglurSpec.Unicode

namespace ReglurSpec.Authoring

/-- Take the last component of the declaration name. For a request structure apply the full unconditional Unicode 15.1 lowercase mapping to the first scalar only: URLLine becomes uRLLine, Þing becomes þing and İD becomes i followed by U+0307 and D. For a function keep the spelling of the last component. Use decoded names in the catalog and title placeholders: a field «港» is referenced as {港}. The handler name and the words in the title do not name a step. -/
@[rule "Use the same short name for the scenario call, action case and vocabulary entry"]
def stepName (declaration : Lean.Name × Bool) (name : String) : Prop :=
  let short := declaration.1.getString!
  name = if declaration.2 then Unicode.lowerInitial short else short

structure Signature where
  requestStructure : Bool
  fixture : Bool
  handlers : Nat
  inputs : List String
  placeholders : List String

/-- Write @[action "deposit {cents}"] on a parameterless structure Deposit. Its fields become inputs to deposit. Bind it to exactly one @[handler] function taking the model and request. Alternatively tag a function Model.deposit taking the model then its inputs. @[fixture] requires a function. Do not tag a handler as a step. -/
@[invariant "Each step has one implementation. Each title placeholder names an input. Reject nested, unmatched and empty braces."]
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
  let mut assigned := ["name", "chapters", "catalog", "start", "perform", "isFixture",
                       "observers", "scenarios", "vocabulary", "title"]
  for field in fields do
    if assigned.contains field then return some (.repeated field)
    unless ["laws", "pickAction", "randomScenarios", "shortest", "longest"].contains field do
      return some (.unknown field)
    assigned := field :: assigned
  return none

structure Assembly where
  visibleSets : Nat
  localSet : Bool
  existingBook : Bool
  fields : List String

@[rule "Select the actions first. Protect the existing book. Check field names in order before checking their values."]
def assemblyProblem (request : Assembly) (first : Option AssemblyProblem) : Prop :=
  first = if request.visibleSets == 0 then some .missingActions
          else if request.visibleSets > 1 && !request.localSet then some .ambiguousActions
          else if request.existingBook then some .existingBook
          else firstFieldProblem request.fields

run_meta do
  Lean.addDocStringCore ``assemblyProblem ("Write chapter followed by a string literal inside a namespace. Optionally add where description := followed by one string literal. An unknown or second field is a syntax error. Check the namespace first, then reject an empty or ASCII-whitespace-only title, then a second declaration in the same namespace. Different chapters may share a title. Reopen the namespace without repeating chapter.\n\n" ++
    "At declare_actions check visible step signatures before excluding models already assembled. Reject an empty selection, then duplicate step names, then different models, then incompatible response or announcement types. A second command cannot extend an existing Action. Use at most one starting from expression of the model type. In a reopened namespace qualify a generated call if the original function shadows it.\n\n" ++
    "At declare_rulebook write a literal title, even an empty one. Prefer the current namespace's Action; otherwise require exactly one visible set. Reject an existing rulebook in this namespace. After an optional where write indented field assignments in any order. An empty block is valid. Report the first bad key at that key, before gathering observers or elaborating values. A generated field is already assigned. For example, laws := false followed by laws := [] fails at the second laws. Replace it with colour := true and the first error is unknown colour. Lean reports term errors when the keys are valid. Diagnostic wording need not match.\n\n" ++
    "Use ordinary Lean terms in the author's scope. laws : List Reglur.Law defaults to []. pickAction : Option (Model → Reglur.Gen Action) defaults to none; a picker function coerces to some. The Nat fields randomScenarios, shortest and longest default to 0, 5 and 35. The Quay example starts with four ships. Its one arrival returns five.\n\n```lean\n" ++
    (include_str "../cleanroom/declarations/Quay.lean").trimAscii.toString ++ "\n```")

inductive AttributeIssue where
  | scope | conflict | kind | braces | unknownInput
  | definition | parameters | request | secondHandler
deriving DecidableEq

structure AttributeIssues where
  handler : Bool
  problems : List AttributeIssue

/-- Read action, fixture and handler attributes on one declaration from left to right. Report the first problem at the offending attribute. A malformed title includes an empty placeholder. Only after the whole title parses, look up placeholders in their order of appearance. -/
@[rule "Check step roles before titles, and the request before handler conflicts."]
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

/-- At declare_actions check each signature completely in step order. A handler belongs at the position of its request, not the position of the function. Require the handler first, then a present, explicit, named model type, then an Outcome for that model. Only then check for extra handler arguments. Check each input in order: explicit, named, fixed type, default independent of the model. Check repeated names last. Report signature problems at declare_actions. -/
@[rule "Finish checking an earlier step before diagnosing a later handler. Check the result before the step inputs."]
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

@[rule "Check each observer in order. Resolve chapter and illustration errors before checking field values in the order written."]
def firstBookIssue (issues : BookIssues) (issue : Option BookIssue) : Prop :=
  issue = bookIssue issues

run_meta do
  Lean.addDocStringCore ``firstBookIssue ("After selecting actions and protecting the existing book, check field names, namespace annotation conflicts, observer types for model selection, then conflicts among annotations selected by model. Describe step inputs, response and announcements before the selected observers. For each observer check the display literal, nonblank text, duplicate code name, duplicate display name, slow flag and record view, in that order. Finish the vocabulary and encoders before checking duplicate chapters, then illustration targets. Report these observer and link errors at declare_rulebook.\n\n" ++
    "Check optional field values last, in source order with the declared expected type of each field. Resolve postponed checks such as a missing numeral instance before moving to the next field. Point to the offending term. Only the first error is required; Lean may report further problems. Keep each expression in the author's scope.\n\n" ++
    "Canal: rename downstream to Far.upstream and change lower to upper. The duplicate code name wins. Remove the handler and make amount implicit: raiseBy comes first, so report its implicit input. Replace 8 with false and [] with false: report longest first. Move laws above longest and report laws first.\n\n```lean\n" ++
    (include_str "../cleanroom/declarations/Canal.lean").trimAscii.toString ++ "\n```")

structure InputBinder where
  name : String
  explicit : Bool
  fixedType : Bool
  defaultReadsModel : Bool

/-- Use global attributes. For an action function or fixture, put the named model type first, then the step inputs. The model binder may be anonymous. Expand grouped binders in order. At declare_actions reject implicit, strict implicit and instance binders, including an implicit model. A step input needs a name and a type independent of earlier values. Request fields follow the same input rules. -/
@[rule "Use explicit inputs with distinct names and fixed types. An input default cannot read the model."]
def stepBinders (inputs : List InputBinder) (accepted : Bool) : Prop :=
  accepted = (decide (inputs.map InputBinder.name).Nodup && inputs.all fun b =>
    !b.name.isEmpty && b.explicit && b.fixedType && !b.defaultReadsModel)

@[rule "Only a default on a function input lets the caller omit that input. Always send its value."]
def mayOmit (input : StepInput) (allowed : Bool) : Prop :=
  allowed = (!input.requestField && input.hasDefault)

/-- Write a literal after action or fixture, or omit it. Preserve an explicit empty title. In a title, braces delimit an exact decoded input name. Do not trim it or treat doubled braces as an escape. Reject malformed or unknown placeholders at the attribute, including the model and the handler's request parameter. Repetition and omission are valid. At each occurrence insert the original input value once: strings without quotes, other ordinary values as compact JSON. Do not interpret braces in a value. Without a title show the encoded action, without quotes for a fieldless case. Prefix setup with `setup: `. Fixtures have titles in examples but no action entry in the catalog. -/
@[rule "Each opening brace starts one named input. Reject unmatched braces and unknown inputs."]
def validTitle (declaration : List String × String) (accepted : Bool) : Prop :=
  let parts := declaration.2.splitOn "{"
  accepted = (!parts.head!.contains '}' && parts.tail.all fun part =>
    match part.splitOn "}" with
    | [key, _] => !key.isEmpty && declaration.1.contains key
    | _ => false)

/-- Write a closed definition of type Reglur.Observer Model View. The view must be a record. Reducible aliases for the observer or the view are valid. Give name and sees explicitly. At assembly use Lean weak-head reduction: name must yield a string literal, and slow must yield true or false. A definition equal to a literal works. Do not run code such as string concatenation to compute the name. Omitting slow means false. Use the last component of the declaration for the vocabulary name and the exact name string for shownAs and sightings. A namespace does not disambiguate equal short names.

At declare_rulebook check only the observers selected for this model for collisions. Reject an empty or ASCII-whitespace-only display name. Compare original names exactly, including case and surrounding spaces. Check code names and display names separately. A slow observer cannot reuse a regular observer's name. -/
@[rule "Give each observer a distinct code name and a distinct nonblank display name."]
def observerNames (names : List (String × String)) (accepted : Bool) : Prop :=
  accepted = (decide (names.map Prod.fst).Nodup && decide (names.map Prod.snd).Nodup &&
    names.all fun pair => !pair.2.trimAscii.isEmpty)

run_meta do
  Lean.addDocStringCore ``mayOmit ("Preserve ordinary Lean function defaults on generated steps and Action constructors, including a default that uses earlier step inputs or a tactic. Lean supplies omitted defaults at the call. Defaults do not make JSON keys optional.\n\n" ++
    "A request is a structure without parameters. Each field supplies a required step input even if it has a structure default. Register the request before its handler. At the handler attribute require two explicit leading parameters: the model and the tagged request itself, without a default. Either binder may be anonymous. Reject an unrelated request, a second handler or a handler also tagged as a step. At declare_actions reject a missing handler, extra handler parameters or a result other than Reglur.Outcome for the same model. Keep generated step names distinct and free in the assembly namespace.\n\n" ++
    "Bakery: sell requires both boxes and size. Change the restock binders to (whole : Nat) (sliced : Nat := whole + 1). Calling restock (whole := 1) then sends whole 1 and sliced 2. Both forms return 9. The setup title reads setup: stock 12 loaves. The sale title repeats the box count.\n\n```lean\n" ++
    (include_str "../cleanroom/declarations/Bakery.lean").trimAscii.toString ++ "\n```")

structure Declarations where
  model : String
  steps : List String
  observers : List (String × String)
  scenarios : List (String × String)

/-- declare_actions gathers the visible steps for models not yet assembled. Require one model, common response and announcement types, and at least one step. Generate Action with a case per step, perform, Scenario, one callable step per case and Model.fresh. Use the model's field defaults unless declare_actions starting from specifies another value. Write calls with several inputs using named arguments. Lean also accepts positional arguments in declaration order.

Fix the action order here, including when a request and its handler come from different files. Use the request's position. Preserve this order in the vocabulary and catalog even when another import path reaches a step earlier. In Harbor, importing Review first reaches Return before Sailing, but the constructors remain depart, arrive. -/
@[rule "Keep step names unique and preserve declaration order in Action"]
def actionCases (input : Declarations) (cases : List String) : Prop :=
  cases.Nodup ∧ cases = input.steps

/-- declare_rulebook "Title" selects the actions declared in the current namespace, otherwise the only declared set. Reject ambiguity. Derive missing ToJson instances at the boundary. The optional where block supplies laws, pickAction, randomScenarios, shortest and longest. Later declarations do not enter an assembled book.

Gather observers and scenarios at this point, even from namespaces outside the book if they use its model. A scenario outside the book has no chapter. An illustration must target a requirement inside the book. Importing an unrelated assembled model with identically named steps or observers does not add them. In Harbor, importing Arrivals before Departures reverses the two scripts without changing the action vocabulary.

The result is rulebook : Reglur.Rulebook Model Action Response Notice. Its catalog is a JSON array encoded as a String. Its vocabulary is an Option String containing the complete driver file when generated. Its chapters list contains name, title, description, parent and references. Use qualified Lean names for identity. Its examples are available as Except String (List Lean.Json). Read these values from the assembled book, without running a driver. -/
@[rule "Gather the visible observers and scenarios for this model in declaration order"]
def gather (input : Declarations) (members : List String × List String) : Prop :=
  members.1 = (input.observers.filter (·.2 == input.model)).map Prod.fst ∧
  members.2 = (input.scenarios.filter (·.2 == input.model)).map Prod.fst

/-- @[rule "Title"] takes an input and possible answer and returns Prop. @[invariant "Title"] takes one view. @[transition "Title"] takes two views of the same type. Use fixed types and nonempty titles. rules_for% [names] and laws_for% observer [names] require decidable bodies.

rules_for% constructs Reglur.Rules Input Answer. Its requirements list contains one record per selected rule in order. Store the qualified Lean name as name, the declared title as title, and the decision function as permits. Preserve the two original binders and apply decide to the body of the rule. This makes the conditions and their field references visible when a reader expands a selected set. Rules.permits accepts a pair exactly when every member permits it. A name can occur only once within one selection. Separate selections can contribute the same check to a combined list.

Both selections require at least one identifier. For laws_for% first elaborate the observer expression without an expected type. It must have type Reglur.Observer Model View; registration as an observer is unnecessary. Visit identifiers from left to right. Resolve the name, check its annotation, then reject a repeated identity even if spelled differently. For a law check its view against the observer before seeking a decision. After finding a decision require Lean.FromJson for the view. Report a missing decoder at the selected law identifier.

Unfold the selected declaration once at its binders. Infer Decidable for that body at the selection site, not for the named proposition. Do not silently use classical logic. Reject a missing decision at the selected identifier. For rules then require the same input and answer types as the first selected rule. Compare types by definitional equality. An unselected proposition needs no decision procedure and remains available to proofs. -/
@[invariant "Select declarations by name, never twice in one selection. Sharing a title does not make two declarations identical."]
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

@[rule "Resolve a requirement to one global declaration before checking its role or type. Several paths to the same declaration count once."]
def requirementName (scope : RequirementLookup) (result : NameResolution) : Prop :=
  result = resolveRequirement scope

run_meta do
  Lean.addDocStringCore ``requirementName ("Use Lean global constant resolution without overloading for each identifier in rules_for% and laws_for% (Lean.resolveGlobalConstNoOverload). Local binders are not candidates. For ordinary unqualified identifiers, inspect non-root enclosing namespaces from innermost outwards. Stop at the first with visible matches, including exported aliases. Otherwise combine opened names and root-level matches. Neither opening order nor a selective open breaks a tie.\n\n" ++
    "Use the names visible at the selection site. A plain open omits protected declarations. An explicit open of a protected name can bring it into scope. Hiding removes only that route; renaming gives a new spelling. Count an export or rename as a path to the original qualified name. A separately defined abbrev is a new declaration. Use relative qualification to narrow the search or _root_.Canopy.Forest.yieldOf to start at the root.\n\n" ++
    "When no declaration matches, report an unknown constant. When several distinct declarations match, report ambiguity with the qualified alternatives. Point at that identifier. Do not filter by annotations, observer view, expected type, decision procedure or previously selected names. Do not retry an outer namespace after a role error. A repeated spelling or alias of a uniquely selected declaration fails the duplicate check at its second occurrence.\n\n" ++
    "Canopy: after open Forest Orchard, neither yieldOf nor capacity alone identifies a requirement. Qualifying both preserves the distinct sources in the order written.\n\n```lean\n" ++
    (include_str "../cleanroom/declarations/Canopy.lean").trimAscii.toString ++ "\n```")

structure RequirementChoice where
  lookup : RequirementLookup
  eligible : Bool
  seen : List Lean.Name

inductive SelectionResult where
  | unknown | ambiguous | wrongRole | duplicate | chosen (name : Lean.Name)
deriving DecidableEq

/-- Start with a well-formed observer for laws. Finish each identifier before starting the next. After unique resolution check competing annotations, then require a rule for rules_for% or an invariant or transition for laws_for%. Here eligible describes that role for a declaration without conflicting annotations. Continue with view, decision and type checks only for a chosen name. -/
@[rule "An ambiguous name fails before the annotation and duplicate checks, even if one candidate was already selected."]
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

/-- Give one global requirement annotation to a Lean definition, including an abbrev. Reject opaque declarations, axioms and theorems. Reject an empty or ASCII-whitespace-only literal title; preserve surrounding spaces. A second annotation would give one declaration two catalog entries. Reject it, including a rule combined with a transition.

Inspect the elaborated type at the attribute. Count grouped binders individually. Each must be explicit, including parameters supplied by an enclosing section. Anonymous binders are valid. Fixed means no universe parameters and no reference to the first binder in the second binder's type, even in a default. Require Prop itself as the result. For a transition compare the view types by Lean definitional equality. A rule can relate different types. -/
@[rule "A rule relates an input to an answer. An invariant takes one view. A transition relates two views of the same type."]
def predicateShape (shape : PredicateShape) (accepted : Bool) : Prop :=
  accepted = (!shape.title.trimAscii.isEmpty && shape.explicit && shape.fixed && shape.proposition &&
    shape.inputs == (if shape.kind == .state then 1 else 2) &&
    (shape.kind != .change || shape.sameViews))

end ReglurSpec.Authoring

namespace ReglurSpec.Behaviour

inductive Resolution where
  | conflict | unique (answer : String) | ambiguous
deriving DecidableEq

/-- Rules.resolve takes a finite list supplied by the caller. With no requirements, every alternative qualifies. A conflict says nothing about unoffered alternatives. Duplicate equal answers count once. -/
@[rule "No permitted answer means conflict. Exactly one determines the answer. More than one means ambiguity."]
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

/-- The laws field of declare_rulebook takes an ordinary Lean term of type List Reglur.Law. Evaluate it in the author's scope. Keep order and repetitions, including across concatenated lists. Each Law has a title, a check of type Seen → Except String (Option Bool), and a source of type Option Lean.Name. Law.ofCheck title check supplies no source. Law.fromDeclaration name law sets the source without changing the title or check. Named selections retain the qualified declaration name, even after filtering or reordering.

Rules.laws takes a reader Seen → Except String (Option (Input × Answer)). Produce one check per requirement, with its title and source. Propagate a read error or none. Otherwise test just this requirement on the pair. For example, Reglur selects validationChecks ++ decisionChecks. On a validation step the six validation checks read the domain and returned decision; the four chapter checks return none.

A Law returns some true, some false, none for not applicable, or an error if it cannot read the step. Initialise before from the fresh model's observers and then use the preceding after-view, including setup. For model-only laws replay concurrent actions in written order. A driver may actually finish them in another order. -/
@[rule "Expose a single action and its response, or no single action and all concurrent responses in request order"]
def outside (step : OutsideStep) (seen : Reglur.Seen) : Prop :=
  step.actions.length = step.responses.length ∧
  (seen.before == step.before) ∧ (seen.after == step.after) ∧ (seen.announced == step.notices) ∧
  (if step.actions.length = 1 then
    (seen.action == step.actions.head?) ∧ (some seen.returned == step.responses.head?)
  else step.actions.length ≥ 2 ∧ seen.action.isNone ∧ (seen.returned == Lean.toJson step.responses))

instance (step : OutsideStep) (seen : Reglur.Seen) : Decidable (outside step seen) := by
  unfold outside; infer_instance

/-- Rules.onAction reads the single action and preceding observer view to select an input. An unselected action or concurrent group has no check for that input. A selected action supplies an Effect with the actual response and resulting view. A missing required view is a read error. -/
@[rule "Check every selected requirement against the same input and proposed effect"]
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

@[invariant "The first applicable refusal returns a refusal with its reason, restores the entry model and discards all announcements"]
def rollback (action : Completion) : Prop :=
  ∀ reason, action.ending = .refuse reason →
    action.result.returned = action.refused reason ∧
    action.result.model = action.before ∧ action.result.announced = []

@[invariant "The first applicable hand back keeps the changes and appends whenever notices after action notices"]
def success (action : Completion) : Prop :=
  ∀ response, action.ending = .handBack response →
    action.result.returned = response ∧ action.result.model = action.current ∧
    action.result.announced = action.notices ++ action.wheneverNotices

structure BlockNames where
  model : String
  groups : List (List String)

@[rule "Read grouped action inputs from left to right. Keep the model name and before separate from all inputs."]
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

/-- A file has at most one open rules block. Its owner is the qualified namespace at rules for. Ordinary Lean commands neither open nor close a block. Entering a section or namespace is legal. Return to the owner for whenever, action and end rules. Closing and reopening the same namespace is sufficient.

Report a nested header at rules for. Report a misplaced clause, action or closing command at that command. Check ownership before clause order or an empty block. Only an action counts towards the minimum. At the end of the file report a missing end rules at the header. After a successful close another block may start. In the same namespace ordinary Lean duplicate-name checks still apply to Action and perform. -/
@[rule "Keep one rules block open across Lean commands. Declare its clauses, actions and closing command in the opening namespace."]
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

@[rule "Define each action immediately. Resolve completion clauses at each action and generate Action and perform only at end rules."]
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

/-- Use the same input type expression for the function and constructor. If only a temporary open makes Litres available at the action, qualify it or keep the open through end rules. Generate the action function and Action without Lean's autoImplicit option: report an unresolved name at the original type, not as a new parameter. Ordinary Lean declarations keep the author's options. -/
@[rule "An input type must be available both at its action and when the block closes."]
def inputScope (scope : InputScope) (firstMissing : Option BlockScope) : Prop :=
  firstMissing = if !scope.atAction then some .ownCommand
    else if !scope.atClose then some .close else none

inductive ActionProgress where
  | noSteps | unfinished | ended

inductive CommandBoundary where
  | needStep | needEnding | nextCommand
deriving DecidableEq

/-- An action takes one or more indented steps. A Lean command, even when indented as a step, cannot be a step. Before any step, report an expected step at the end of the action header. After steps without an unconditional ending, report the missing ending at the action. After the ending, a Lean command stands on its own. A further action step instead is unreachable. Ordinary Lean expressions within a step may use local declarations. -/
@[rule "A Lean command can follow a complete action but cannot interrupt its steps."]
def commandBoundary (progress : ActionProgress) (result : CommandBoundary) : Prop :=
  result = match progress with
    | .noSteps => .needStep
    | .unfinished => .needEnding
    | .ended => .nextCommand

inductive OnMismatch where
  | refuse | handBack | other
deriving DecidableEq

/-- In a block, let name := value binds a local for the remaining steps. For a pattern, use Lean matching. Without else require an exhaustive match. With else write exactly one unconditional refuse or hand back. Reject a conditional ending, announcement or assignment at that alternative. The success path still needs its own ending. Check action inputs before steps and steps in source order. Report a step after an unconditional ending at the first unreachable step. Report a missing ending or incomplete match at the action.

On a mismatch skip all subsequent steps. Evaluate the alternative in the scope before the pattern, with the tentative model and notices. Refusal rolls back. Hand back finishes successfully, including whenever notices. A successful match makes its bindings visible only to subsequent steps. -/
@[rule "A pattern must cover every case or give an unconditional ending for a mismatch."]
def patternEnding (pattern : Bool × Option OnMismatch) (valid : Bool) : Prop :=
  valid = match pattern.2 with
    | none => pattern.1
    | some .other => false
    | some _ => true

open Lean in
run_meta do
  addDocStringCore ``blockScopes ("The header, each whenever, each action and end rules are separate Lean commands. Interleave ordinary definitions, proofs, opens and other commands. They keep their usual scope after end rules. A helper can use an earlier action but not a later one. It inherits neither action inputs, before, the current model binding nor the automatic constructor opens. A doc comment on an action documents its function. A doc comment on end rules documents Action.\n\n" ++
    "Resolve simple response and notice type names for constructor opens at the header. Check the form of each whenever immediately, but elaborate its condition and notices in every action's Lean scope, outside action inputs and locals. An open limited to one action does not extend to the next. Keep model and input types available at end rules too: the generated declarations use those type expressions again. Generate constructors in action order, ignoring intervening commands.\n\n" ++
    "CanalGate: capacity is declared after the clause but before both actions. A proof and a helper can already use fill before preview is declared. Starting at six litres, fill 1 announces rose then full. Starting at six, preview instead returns eight, keeps six and announces nothing.\n\n```lean\n" ++
    (include_str "../cleanroom/CanalGate.lean").trimAscii.toString ++ "\n```")
  addDocStringCore ``blockInputs ("Write (small large : Nat) for two explicit inputs of the same type. Use the same names, types and order on the action function and Action constructor. Reject a repeated input at its second occurrence. The action name may also be an input. Use ordinary Lean identifiers, including quoted names. Generated bookkeeping must not capture user names.\n\n" ++
    "Reserve before for the entry model and the name after rules for for the current model. Reject before as the model name. Neither name may appear as a bare identifier in a block let pattern. This restriction does not extend into ordinary Lean expressions. Assign the whole current model or a field path rooted at its name. Reject any other assignment at its target.\n\n" ++
    "With named response and notice types their constructors are available unqualified in the action, as are the constructors of the named reason type taken by refused. Lean resolves ambiguous names. Each whenever may contain several announce lines, each with its own optional if. Evaluate these in the block scope with before and the final model. Action inputs and locals cannot change their meaning.\n\n" ++
    "Sorting: a missing label returns the tentative attempt number but restores the entry model. Replace else refuse .missing belt.attempts with else hand back .packed belt.packed to keep the attempt and its inspection notice. An input renamed minimum does not change the threshold of two.\n\n```lean\n" ++
    (include_str "../cleanroom/Sorting.lean").trimAscii.toString ++ "\n```")
  addDocStringCore ``rollback ("Import Reglur.Syntax explicitly. Open with rules for m : Model, handing back Response, announcing Notice. Write at least one action. Follow each name with zero or more (input : Type) binders and indent its steps. No colon follows the header. Close with end rules.\n\n" ++
    "Evaluate steps in order. before denotes the entry model. let binds a value. m.field := value updates the model that later steps see. Write refuse reason if condition, or let pattern := value else refuse reason. On a true condition or failed match, evaluate the reason with the changes so far, then roll back. The response is .refused reason, not the reason itself. The response type must provide this constructor when refusal is used. Ordinary Lean functions have no automatic rollback.\n\n" ++
    "Pantry: a shortage uses the tentative reservation to calculate the missing quantity. Neither the reservation nor its notices survive.\n\n```lean\n" ++
    (include_str "../cleanroom/Pantry.lean").trimAscii.toString ++ "\n```")
  addDocStringCore ``success ("Write announce notice or hand back response, optionally followed by if condition. A false condition skips only that step. End each action with an unconditional hand back or refuse. Reject steps after either unconditional ending. Each announcement uses the values at its own step. On success evaluate each whenever condition, announce notice clause in declaration order against the entry and final models. Write these clauses before the actions. Keep repeated notices.\n\n" ++
    "Each action defines a function taking the model first, then its inputs in declaration order. Generate Action with one constructor per action, Repr, DecidableEq and Inhabited. perform takes the model and an Action and returns the same Reglur.Outcome as the function. This block does not declare Scenario.\n\n" ++
    "Press: using the last sheet completes printing early. The two matching clauses still add notices. A failed refill restores the pause setting.\n\n```lean\n" ++
    (include_str "../cleanroom/Press.lean").trimAscii.toString ++ "\n```")

end ReglurSpec.Behaviour

namespace ReglurSpec.Recording

structure ScenarioDeclaration where
  title : Option String
  closedScenarioUnit : Bool

@[rule "Require a title literal and a definition of Scenario Unit with no remaining arguments"]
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

/-- In Reglur.Scenario the first four type arguments of a scenario operation are implicit. So are α (the result or compared type) and View. Ordinary Lean named arguments can supply them. Use the exact names, including case. For example, times (α := Nat) 2 reading is valid. An unknown name such as amount in times (amount := 2) reading points to the opening parenthesis.

The pure helpers check (what : String) (holds : Bool) and checkEqual (what : String) (actual expected : α) return Option String for verify. Success gives none. Failure gives some what, with the usual labelled values appended for checkEqual. The latter requires Repr α and Decidable (actual = expected), not BEq α. -/
@[rule "Allow named arguments for the scenario helper's declared inputs and implicit types."]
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

/-- Take the definitions of this module, identified by qualified name. Mark a definition as recovered if Lean inserted a synthetic placeholder for a body error. Include all references in the body, even in a branch that would not execute. Recursion by itself is not an error. -/
@[rule "A body error prevents recording every scenario that depends on the faulty definition, but not unrelated scenarios."]
def blockedByBody (input : List LocalDefinition × String) (blocked : Bool) : Prop :=
  blocked = (affectedDefinitions input.1).contains input.2

@[rule "Check the entire body before recording. Run only a well-typed, tagged scenario with the required signature."]
def scenarioStage (body : ScenarioBody) (stage : ScenarioStage) : Prop :=
  stage = if !body.wellTyped then .bodyError else if !body.tagged then .helper
    else if !body.closedScenarioUnit then .wrongSignature else .record

run_meta do
  Lean.addDocStringCore ``scenarioStage ("Elaborate every helper as an ordinary Lean definition, even when never called. Type-check a repeated body even at count zero and statements after a failing condition. Do not execute an untagged helper until called. A well-typed helper can therefore contain a failing expectation, a read before any step or an empty group. In a do block let n := ← returned is a read, just like let n ← returned.\n\n" ++
    "Keep Lean's body diagnostics. If Lean recovered from an error with a synthetic placeholder in this scenario or in a definition it depends on in this module, do not evaluate or register that scenario. Follow local references through helper calls. Do not add a failure at the attribute or a secondary cannot-evaluate error. Check unrelated declarations independently. An explicit sorry is not error recovery: reject an unevaluable scenario at its attribute.\n\n" ++
    "Tide: replacing times 2 reading by together reading fails at reading: the group requires Scenario Unit. Replacing it by times 0 42 fails at 42: Lean needs OfNat for the expected scenario type. Replacing checkLevel 2 by checkLevel 3 instead gives a scenario failure at the attribute after two steps.\n\n```lean\n" ++
    (include_str "../cleanroom/scenarios/Tide.lean").trimAscii.toString ++ "\n```")

structure EqualitySupport where
  decidable : Bool
  boolean : Bool
  printable : Bool

/-- For a direct equality, lack of a printer suppresses extra detail, not the check. The explicit Boolean helper and the pure equality verdict both promise to print values. -/
@[rule "Require the comparison and printing capabilities of the chosen equality check."]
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

/-- Elaborate expect p as a decision on the parenthesized condition, decide (p), with the call located at expect. Retain the source positions of nested expressions and lifted reads. If a direct equality cannot supply printable values, discard that attempt and elaborate the ordinary decision. Do not report errors from the printing attempt.

In Tide, expect "high" and expect (← see gauge) fail at expect: neither is a proposition or Boolean. In expect (← returned) = "high" the error is at the string, which must be a Nat. In expect 2 = "two" Lean infers String and needs OfNat String 2 at the numeral. A missing Decidable instance points at expect or the explicit expectThat call. Explicit expectEqual requires BEq and Repr at that call. Preserve Lean's first cause and position; generated names, hints and subsequent recovery diagnostics need not match. -/
@[rule "Point at the bad operand inside a condition. Point at expect when the whole condition cannot be decided."]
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

@[rule "Report the first failed condition at its source line. Show both sides of a direct equality when printable."]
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

/-- In a do block expect takes a decidable Lean condition. Elaborate the whole condition with Lean's usual inference, including coercions, overloaded literals, empty lists and constructor notation on either side. Use the same decision whether or not a value has Repr. In particular, a custom BEq cannot change the truth of a = b. For a Boolean condition such as a == b check that the Boolean is true. Parentheses around the entire equality prevent the extra diagnostic but do not change the decision.

The explicit helper expectEqual actual expected requires BEq and Repr and uses ==. On failure it gives expected VALUE, then but the rules give VALUE on a new line. It does not add a source location. -/
@[rule "Decide equality as written. Printing the two values must never change the answer."]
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

@[rule "Count a completed concurrent group as one step. Show the orders leading to a failed assertion."]
def pathMessage (failure : PathFailure) (text : String) : Prop :=
  let orders := failure.orders.map fun order => String.intercalate ", " (order.map toString)
  let suffix := if failure.assertion && !orders.isEmpty then
    "\n  when the steps taken together happen in the order " ++ String.intercalate "; then " orders
    else ""
  text = s!"after {failure.completed} steps: {failure.message}{suffix}"

run_meta do
  Lean.addDocStringCore ``pathMessage ("Open Reglur.Scenario. For the generated Scenario type, write ordinary Lean helpers with parameters and any result X. Only a tagged scenario must return Unit. quickly (steps : Scenario X) : Scenario X preserves the result. times (count : Nat) (steps : Scenario X) : Scenario Unit discards each result. together (steps : Scenario Unit) : Scenario Unit needs BEq on the model. see observer returns Scenario View; returned returns Scenario Response and announced returns Scenario (List Notice). A stand-alone step takes the Unit result. An unconstrained binding, even let _ ← step, asks for the response. Pin the step to Scenario Unit if gathering it inside a generic helper.\n\n" ++
    "fail (message : String) : Scenario X stops with that message. expectThat (condition : Prop) [Decidable condition] (otherwise : String := \"what was expected does not hold\") : Scenario Unit fails with otherwise when false. verify (verdict : Option String) : Scenario Unit fails on some message. expectEqual (actual expected : X) : Scenario Unit uses the comparison described above. All these failures and failed expect conditions append completed group orders, but structural errors and unavailable reads do not.\n\n" ++
    "At the scenario attribute run from the fresh model. Stop at the first failing path. Number positions from one. Search depth first, trying the last remaining position first. Visit each model and remaining positions once per group. When all remaining actions preserve the model, append their positions in original order. Keep the first order for each distinct final model. Run the continuation in that order of discovery. For several groups retain the order for each. Check for divergent scripts only after every path succeeds; count the first path's steps and compare observation modes as well as requests.\n\n" ++
    "Use these reasons for invalid groups: `together` cannot be used inside `together`; run fixtures separately, outside `together`; inside `together` a step cannot be asked what it handed back: that depends on which step came first; `together` needs at least two steps. If the search exceeds its limit report: the steps taken together can leave more different models on the way than can be looked at: take fewer together, or steps that get in each other's way.\n\n" ++
    "For an unavailable read report nothing has been done yet, so nothing was handed back or the latest steps were taken together, so no one thing was handed back. For announced replace handed back with announced. For different scripts report: what this scenario does after `together` depends on which step came first, so there is no one list of steps to replay.\n\n" ++
    "Beacon: race first tries 2, 1, leaving green. Then 1, 2 leaves red. Replacing the last expectation with expect colour = .red fails after 3 steps in order 2, 1. Calling light colour instead would make the script depend on the order.\n\n```lean\n" ++
    (include_str "../cleanroom/scenarios/Beacon.lean").trimAscii.toString ++ "\n```")
  Lean.addDocStringCore ``scenarioShape ("After declare_actions write @[scenario \"Title\"] on a definition. Preserve the literal exactly, including empty or whitespace-only titles. @[scenario \"\"] is valid. For @[scenario] point at the closing bracket and report that a string literal was expected. An abbreviation for Scenario Unit is valid. Reject a parameter, another result type or an unrelated definition at the attribute: `@[scenario]` goes on a definition of type `Scenario Unit`.\n\n" ++
    "Check the body at declaration time from a fresh model, before declare_rulebook. Keep successful scenarios in declaration order, even when titles repeat or no actions occur. Mill records two, five, zero and one steps respectively. Only the first three steps of the second script skip slow observations.\n\n```lean\n" ++
    (include_str "../cleanroom/scenarios/Mill.lean").trimAscii.toString ++ "\n```")
  Lean.addDocStringCore ``diagnostic ("expect introduces no names. Stop at the first failure. Point the compiler error at the scenario attribute. Give the title and the number of completed steps, including earlier iterations. For a failed condition give the file, the one-based line of expect and the original condition, including line breaks and embedded reads. A read before the first step fails instead: distinguish no response from no announcement and report zero steps.\n\n" ++
    "Only an outermost actual = expected with Repr for the compared type adds values. Label the right value expected and the left value the rules give. Use Lean representations, including quotes on strings. Without Repr, still check the equality. Parentheses around the entire equality, Boolean == and compound conditions get no value pair.\n\n" ++
    "Insert these invalid declarations before end Mill. For Wrong amount the message starts with the rules do not meet the scenario \"Wrong amount\". Follow it with after 2 steps: FILE:LINE: expect (← returned) = 6. On separate lines show expected: 6 and the rules give: 5. Use the same labels for a single step. The loop fails on its third grind, expected 3 and model result 2. Each later declaration is checked independently.\n\n```lean\n" ++
    (include_str "../cleanroom/scenarios/Invalid.lean.inc").trimAscii.toString ++ "\n```")

structure Context where
  steps : List Step
  quick : Bool
  gathering : Bool

/-- @[scenario "Title"] defines a Scenario Unit. A step alone discards its response. Bind it with let result ← step to use it. returned and announced read the most recent single step. see observer reads the current model even before the first step. Reads and expect do not add steps.

For each (title, body) in book.scenarios, evaluate body book.perform { model := book.start }. On success each pair contains the scenario result and a recording with an array of steps. A Step contains actions in request order and a thorough flag. Keep the corresponding (title, result) in book.recorded, including failures. The scripts list contains the successful recordings followed by generated scripts. Each script has a name and a list of steps. -/
@[rule "Before the first step or immediately after together there is no single response or announcement to read"]
def latest (context : Context) (available : Bool) : Prop :=
  available = context.steps.getLast?.any (fun step => step.requests.length == 1)

/-- times n repeats a block sequentially exactly n times, ignoring its result. quickly temporarily skips slow driver observations, restoring the enclosing mode on exit. A failing expect stops recording with the completed step count and any concurrent order that led to the failure. -/
@[rule "Record each single action immediately except while collecting a concurrent group"]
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

/-- Gather actions without executing them until the group closes. Inside, see, returned and announced still read the state on entry. An action must discard its own response. For repetition write times 12 (readDigit : Scenario Unit) so Lean does not infer a response that times would later discard. The enclosing quickly mode at entry determines whether the whole group is thorough.

During declaration reject a nested group on entry. At each gathered step reject setup before checking whether the caller asks for a response. An expectation may fail while collecting, before the group counts as a step. Only after the body succeeds check for at least two actions and then the search limit. After the group, returned and announced fail until a single step completes. Distinguish this from no action yet. -/
@[rule "A together block needs at least two actions. Do not nest blocks, ask an action for its result inside the block or include setup."]
def admissible (group : Group) (allowed : Bool) : Prop :=
  allowed = (group.actions ≥ 2 && !group.nested && !group.asksForResponse && !group.containsSetup)

/-- During recording count each distinct pair of model and remaining request positions once, including the initial and completed pairs. If every remaining action would leave the current model unchanged, finish that branch here without counting any more pairs. Twelve reads of an unchanged board need one pair. Twelve increments need 4096, one for each subset of positions, even though the requests are identical. -/
@[rule "Reject a group if recording from one starting model needs more than 3000 configurations"]
def recordable (configurations : Nat) (withinLimit : Bool) : Prop :=
  withinLimit = decide (configurations ≤ 3000)

/-- In replay count only unfinished configurations that still match the response and announcement prefix. Distinguish model, remaining positions, handle bindings and number of announcements so far. If every remaining action preserves the model and announces nothing, check their responses in request order without further branching. Start a separate count for each incoming possibility. Merge the final possibilities by model and bindings across all searches. Exceeding a limit interrupts the run; it is not evidence of a wrong response. -/
@[rule "Allow up to 3000 configurations per replay search and 2000 distinct possibilities after a step"]
def replayable (counts : List Nat × Nat) (withinLimit : Bool) : Prop :=
  withinLimit = true ↔ (∀ n ∈ counts.1, n ≤ 3000) ∧ counts.2 ≤ 2000

/-- Keep distinct handle bindings even if the underlying models are equal. A later observation may distinguish them. If a request would differ, send nothing for that step and end run with status 2. A readable report that leaves no possible order is instead a disagreement, status 1. -/
@[rule "All surviving alternatives must agree on one translated request before asking the driver"]
def unambiguous (requests : List String) (request : String) : Prop :=
  requests ≠ [] ∧ ∀ candidate ∈ requests, candidate = request

end ReglurSpec.Execution.Concurrency

namespace ReglurSpec.Execution.Identity
open Lean Reglur

structure Allocation where
  known : List Binding
  offered : Binding

/-- Write Reglur.Handle "locker" for a key the system allocates. Use a natural number such as 1 in the model. The number never goes to the driver as a key. Match each occurrence against a JSON string, even when nested in a list or record. A name conflict rules out this particular order, not necessarily every order. A different kind may use the same text. -/
@[rule "Accept a name if it preserves existing bindings and keeps handles of the same kind distinct"]
def allocation (input : Allocation) (allowed : Bool) : Prop :=
  allowed = true ↔ distinct (input.offered :: input.known)

/-- Write Reglur.OwnName "member" for text chosen by the author. With run abc123-002, ⟨"Jo"⟩ becomes Jo-abc123-002. Reset all handle bindings at start, even when reusing the driver process. -/
@[rule "Begin each script with no bindings, regardless of how the preceding script ended"]
def reset (_previous : List Binding) (initial : List Binding) : Prop :=
  initial = []

/-- Look for the first string at the position of each unbound handle, descending by object key and array position through responses, then notices and observer views. Never reassign a binding or reuse another handle's name within a kind. Start a fresh binding set for each script. -/
@[rule "Translate a handle to the system's name. If unknown, send ?kind-index as an ordinary unknown name."]
def translated (input : Names × String × Nat) (sent : String) : Prop :=
  sent = (input.1.lookup input.2).getD s!"?{input.2.1}-{input.2.2}"

/-- Apply the same substitution recursively to requests and expected outcomes. Do not add a suffix to ordinary String fields. Reports without a run identifier show the author's original text. -/
@[rule "Mark an own name with a hyphen and the run identifier"]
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
