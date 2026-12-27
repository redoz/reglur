# Writing a rulebook, and a driver for it

This walks through the vending machine in `examples/vending/`, first as the
person who writes the rulebook and then as the person who writes a driver.
The preview and print examples use the [banking rulebook](../examples/banking/).

For organising a larger book across files, see [Chapters](chapters.md).
For describing which answers an operation may give, see
[Declarative rules](declarative-rules.md).
For using one claim in a proof and against a driver, see
[Declarative laws](declarative-laws.md).

## Sharing a rulebook

Run `lake exe vending report vending.html` in the vending example, or
`lake exe banking report banking.html` in [banking](../examples/banking/README.md)
to see a domain diagram and declarative rules. Open the file in a browser.
The book works offline. Enable JavaScript for the scenario builder, chapter
filters and compiler tooltips.

To include **Print / PDF** in the HTML reader, generate the PDF first.
Run these commands in
`examples/banking`:

```sh
lake exe banking report --typst banking.typ
typst compile --ignore-system-fonts banking.typ banking.pdf
lake exe banking report banking.html
```

The first command writes a standalone source file. Only the second needs
[Typst](https://typst.app/) (tested with 0.15.1). It works offline with
the compiler's bundled fonts. The HTML command links to a PDF with the same
base name in the same folder if one exists. Regenerate both editions after
changes and share the two files together. Both editions use the same numbers.

In the HTML book and audit, select any numbered heading to close or reopen
its section. The items you expanded inside stay open. Follow a link in the
contents to reopen a section. Diagrams resize with the reading pane. Select
the domain model to see the whole diagram fitted to the screen.

In the PDF, follow evidence links to written scenarios, selected checks, and
proofs. Scenarios appear under their chapter headings and keep their original
numbers. For example, **S01.2** links to the second step of **S01**. The tables
show each step’s expected response and flag broken or unreadable checks.
The **Checks** appendix lists passing model checks and links to the steps
where they passed.
The **Lean reference** appendix contains the checked statements, theorem
types, definitions, and fenced Lean samples. Follow the page number beside
a domain or scenario heading, **Lean statement**, or **Lean example** to
the code. Each entry links back to the main text.
The source embeds the full publication data, including observations.
Both editions recognise qualified names, mixed-case identifiers, names
with underscores, annotations, command options and literals in prose.
Use backticks for a complete expression or an ambiguous name such as
`sell`. The book preserves the original title for command selection. Use fenced
blocks labelled `lean` or `json` for longer examples. The print edition
highlights both languages, preserves Lean indentation and indents nested
JSON, including one-message-per-line transcripts.

Both editions identify the generator as
`VERSION+lean.LEAN_VERSION.sha.COMMIT`. The commit is the short Git SHA of
Reglur when the report module was compiled. A `.dirty` suffix indicates
staged, unstaged or untracked changes in that checkout. Ignored files
do not count. If Git metadata is unavailable,
the version ends after the Lean version. Each printed page carries this
credit in the centre of its footer.

### Link file names to source

Set `sourceLink` in `declare_rulebook` to make the file name clickable in
HTML source windows and the PDF appendix. For GitHub, supply the repository,
the book's revision and, if needed, the directory containing the Lean files:

```lean
declare_rulebook "Payments" where
  sourceLink := fun s => some (s.github "team/payments" "v1.2.0" "spec")
```

For `Rules/Transfers.lean` lines 42–51, the link ends in
`/blob/v1.2.0/spec/Rules/Transfers.lean#L42-L51`. Use the full commit ID
for a permanent link. Omit `"spec"` if the files start at the repository root.

For an internal viewer, supply an ordinary Lean function:

```lean
def internalSource (s : Reglur.SourceLocation) : Option String := do
  guard (s.file.startsWith "Rules/")
  return s!"https://code.internal/view/{s.encodedPath}?from={s.firstLine}&to={s.lastLine}"

declare_rulebook "Payments" where
  sourceLink := internalSource
```

`s.declaration` is the qualified Lean name, `s.file` is the relative path,
and `s.encodedPath` escapes each path component for a URL. Both line numbers
are one-based and inclusive. Return `none` to leave a path plain. Generated
statements without original source never call the function.

Use HTTP or HTTPS addresses without credentials. Both editions contain the
URLs you return. The reader only contacts the viewer when someone follows
a link. The embedded source remains available offline.

### Write a requirement in controlled English

In the [banking rules](../examples/banking/Banking/Rules.lean), start
with an empty sentence:

```lean
@[invariant "Closed accounts hold no money"]
def closedAccountsAreEmpty (book : Ledger) : Prop :=
  requirement% book ""
```

Place the cursor on the string. In Lean's **Infoview**, choose **apply**
beside a suggested sentence. Each choice fills one more placeholder.
For this example, choose **account**, **status**, **Closed**, then
**balance** and **must be**. Replace `{number}` with `0` and keep the final full stop.
Lean treats the sentence as incomplete until you fill every placeholder.

Choose **must not be** to forbid a value under the same condition.
For example, “For each account with status Active, the balance must not
be 0.” restricts active accounts only. This is an illustration, not a
requirement of the bank.

For a single record, start with `requirement% run ""`. Select an
enumeration field and a value, then the field to constrain. You can
compare it with a natural number or another field of the same declared
numeric type. Here is [Reglur's own rule for a passing run](../rulebook/ReglurSpec/Execution.lean):

```lean
@[invariant "A passing run must complete every planned step."]
def complete (run : Run) : Prop :=
  requirement% run "If the status is Passed, the completed step count must be the planned step count."
```

For a rule with an enumeration as its answer, supply the input and the
answer. The first choices come from the input. The final choices come
from the answer type. For example, using Reglur's `Result` and `Status`:

```lean
@[rule "An interruption cuts the run short."]
def interrupted (result : Result) (status : Status) : Prop :=
  requirement% result status "If the finding is Interrupted, the response must be Cut short."
```

**Must not be** excludes just one response. When the condition is false,
the rule leaves every response open.

For a transition, supply both views, **before first**. Start with
`requirement% before after ""` to see the available changes.

```lean
@[transition "Money is neither created nor lost"]
def conservesMoney (before after : Ledger) : Prop :=
  requirement% before after "The total must stay the same."
```

You can keep a field unchanged or compare a named sum or count that
Reglur can explain. For natural numbers, **must not increase** allows a
decrease or no change. **Must not decrease** allows an increase or no change.

The wording, spaces and case matter. If two declarations have the same
English reading, use their Lean names in a handwritten proposition instead.

### Preview a rule as you write it

Put `#eval` directly below a rule, invariant or transition. The two
backticks tell Lean to resolve the name in the current namespace.

```lean
@[invariant "Closed accounts hold no money"]
def closedAccountsAreEmpty (book : Ledger) : Prop :=
  requirement% book "For each account with status Closed, the balance must be 0."

#eval Reglur.preview ``closedAccountsAreEmpty
```

Lean shows the result in the editor:

```text
Closed accounts hold no money

For each account with status “Closed”:
  The balance must be 0.
```

The preview uses the same English reading and decision rows as the report.
Lean checks the sentence as `∀ a ∈ book.accounts, a.status = .closed → a.balance = 0`.
If the reading is incomplete, it shows the checked Lean statement instead.
You can preview a declaration before assembling a rulebook or writing a driver.

### Read the report

The [domain model](https://redoz.github.io/reglur/#concept-map) shows each
entity once, even when several relationships share it. The compact view shows
the names and labelled arrows. Follow each arrow from the first entity in
the relationship to the second. A shaded boundary groups the entities of a
`@[domain]` snapshot when they fit together. The boundary stays visible
when you show properties, as long as all members are in view. The expanded
card and print edition list every snapshot that includes the entity,
including those that share it with another snapshot.

Follow an arrow to the card at its tip. When a relationship connects two
instances of the same type, the arrow loops back to that card. For example,
a use case can include another use case. Select a card or an arrow label
in the viewer to open its definition.

Select **Show properties** to see each entity’s fields, their types, and which
field identifies the entity. The label in the middle of a line names the relationship.
The count beside each entity tells you how many of those entities can relate
to one at the other end. For example, “1 to 20” beside Seat and “Exactly 1”
beside Order mean that one order has one to twenty seats and each seat
belongs to one order. The entities stay in the same rows and columns. **Hide properties**
returns to the compact view. Both previews show the entire model at any
screen size.
Without JavaScript the book opens with the fields visible.
Print includes the compact drawing when it fits, then the definitions.

Tap or click either preview to open it full screen. Pinch or use the mouse
wheel to zoom, drag to pan, and select × or press Escape to return.
As you zoom, the text and shapes grow while the lines keep their thickness.
In the viewer, select a name in the compact drawing to read its definition.

With fields visible, point to a name or focus it to read its definition.
Use `diagramNotes` in `declare_rulebook` to keep a few explanations visible.
Choose a constraint that might surprise a reader or explain a design decision.
The diagram uses the Lean documentation on the named declarations. For
example, Reglur explains why it records one script per written scenario:

```lean
  diagramNotes := [``Recording.records, ``Authoring.belongsTo]
```

By default, the diagram has no notes. A dashed line connects each selected
note to its entity or relationship.
Select the `</>` icon beside a name to open its declaration in a popover.
Press Escape or select the close button to return to the diagram. Select the
reference count on the entity to open its rules and laws in a popover.
**Uses** identifies fields referenced directly or through published definitions.
**Evidence** links to the related scenarios, checks and proofs.

An action map shows independent conditions on responses from rules checked
in written scenarios. Several rows can apply together. There is no implicit
“else”. Select a response with a chevron to see the rule,
its evidence, and its checked statement.

For example, **Proved exhaustive by P11** links to the Lean proof that the
displayed rules permit exactly one response for every input. The proof
doesn’t tell you which inputs the scenarios exercised. Without the link,
exhaustiveness is unknown.

To publish this result for a [derived decision](deriving-handlers.md),
use `@[decision "Title"]`. Open its proof to see the answer type and
follow **Governing rules** back to each requirement. **Used by** links
to the actions and events that refer to the decision in their model.
The link is present even when no written scenario takes that branch.
Only a response
enumeration with at least two alternatives can earn the exhaustiveness
caption. A decision about a register, reply and announcements has its
own proof in the same section.

You can also annotate a theorem with `@[evidence "Title"]`.
Quantify over the input and response without additional assumptions. State
that the conjunction of rules on those two arguments holds if and only if
the response equals an answer computed from the input. See
[`answer_is_forced`](../rulebook/ReglurSpec/Decisions.lean). A proof that
the expected answer satisfies the rules establishes only one direction.

The report uses the book's annotated entities, relationships, lifecycles,
chapter titles, action inputs, rules and laws. Expand a rule or law to
read its requirements. For supported expressions, Reglur derives short
English sentences or a decision table from the Lean definition. Read the
table from the top. The first matching condition determines the response.
When a diagram is available, it appears first. Open **View definition**
below it to read the requirements without losing the diagram. Otherwise,
the explanation appears directly.

**View source** shows the Lean declaration as written, with its source-relative
path and original line numbers. Hover over a name or expression, or focus it
with the keyboard, to see the type Lean inferred there. Function tooltips include
the signature and a short description when available. If the source was unavailable
at build time, the report shows the checked statement without line numbers.

Hover over a field in the domain model to see its Lean type definition.
If the type has no definition in the book, the preview shows the enclosing
structure when available. You can also focus the field with the keyboard.
In source previews, follow the domain link to find the field in the diagram.

Select a name with a dotted underline to expand its definition below the statement.
If the same declaration occurs several times in that statement, select any
occurrence to open or close the shared definition. You can follow further
definitions there. A solid underline links to the
domain model. If Reglur cannot translate the whole statement, the checked
Lean remains available without a partial translation.
The separate checks list shows the checks
actually selected for execution. Declaring a rule alone doesn't select it.

Follow a use case to its requirements and scenarios, or expand an action or event.
**Requirements checked** lists the rules and laws that the model checked
for this action or event in written scenarios. Different inputs or earlier
steps may bring other requirements into play.
**Scenarios** links to each scenario and to the exact steps, including
simultaneous steps. Follow the action or event number before a step title
to return. Expand **Model checks** to see the requirements for that step.
A tick means the prediction passed the check. Failed or unreadable checks
open the list automatically. Model checks run without the SUT.

Expand [Time passes](https://redoz.github.io/reglur/appointments.html#E01) to
see why an hour can pass without a reminder. For a direct `List.map` that
constructs one announcement per item from a named collection, Reglur shows
the empty case and the expected announcement. This does not imply delivery.

Expand [Book an appointment](https://redoz.github.io/reglur/appointments.html#A02)
to follow the activity diagram. Follow the **Yes** or **No** arrow from each
question. Select a response with a chevron to see
which answers lead to it.
Open the definition beneath the diagram to compare the decision
with its table. The enclosing conditions still apply.

Lean builds the branches from checked decisions, including ordered `if`
tests and supported `Option` matches in action handlers. A guard without an
English reading appears in Lean. The diagram summarises response kinds and
fixed reasons. Open the statement for returned values, notifications and
state changes. An unrecognised branch structure gets no diagram.

Select an arrow in the [account lifecycle](https://redoz.github.io/reglur/banking.html#transition-1-3)
to see which requests change the status. For example, closing an active account
requires a zero balance. Follow **Decision** to the expected response, **Effect**
to the state update, or **Scenario** to the step that illustrates the change.
Reglur matches the two rules by their checked declarations. An example alone
cannot establish a condition for a transition.

For a proof about a transition, include `lifecycleName.Allows before after`
in the theorem's conclusion alongside the rule or law it proves. For example,
[`allStepsAgree`](../rulebook/ReglurSpec/Execution.lean) proves that the run
can move from Running to Passed and that this verdict agrees with the rule
when all steps agree. Select the arrow to open the proof and its requirements.
Reglur matches the lifecycle and both states in order. A transition that the
theorem assumes does not count as a conclusion.

Open **Scenarios** in the HTML book. Read down the table to compare each
action with its expected response and observations. Select a step title for
details. In banking scenario S02,
the repeated payment gets the same response, but only the first request
changes the balances.

The model supplies each scenario’s expected responses and before/after
observations. After a `together` group the report shows
the steps without predicting a particular ordering. Review the example
values before sharing the file: it contains the observations, including
those in collapsed sections. Generating a report doesn't run the SUT.

### Who takes part?

In [appointments](https://redoz.github.io/reglur/appointments.html#S25), Omar books
first. Jane's appointment starts earlier, so her reminder goes out first.
The table lists expected notifications in announcement order.
The example does not specify their timing relative to the response.

To identify participants, define `Reglur.Participants Action Notice` after
`declare_actions` and set `participants := participants` in `declare_rulebook`.
See [the appointment roles](../examples/appointments/Appointments/Rules.lean).
`system` names the recipient of requests. `requester` maps an action to
a role and optional name, or `none` for an event such as time passing.
`notification` maps each announcement to a recipient and message. A role
and name together identify a lane in the scenario builder. Use the same values for the same person
in the same role.

If you omit `useCases`, the diagram groups requests by role. Lean checks the requester with symbolic
inputs. For example, a customer name can vary while the role stays `Customer`.
If the role itself depends on the input, the diagram omits that request.
Only `@[action]` declarations can appear here. `@[event]` and `@[fixture]`
never acquire a requester, even if a catch-all mapping returns one.
An action with no known requester remains an action.

Expand a [bank transfer](https://redoz.github.io/reglur/banking.html#S01) to see an
**object diagram** of the expected accounts and owners after that step.
One observer must return a domain snapshot containing both collections.
Reglur recognises direct equality with the target key, groups up to four
lifecycle resources by owner, and skips ambiguous or incomplete snapshots.
The same Lean-generated diagrams appear in the standalone Typst edition.

Use `fieldFormats` to show a natural number in domain units. For example,
the banking book pairs the qualified projection `Account.balance` with
`euros : Nat → String`. The resource table and object diagram share the
result. Identity and change detection still use the original integers.

Check `participants.notifications (← announced)` in a scenario to verify
the recipients and messages. The runner compares the original announcements
in order. Send `[]` for silence. Missing or `null` announcements interrupt
the comparison because the driver cannot confirm what was delivered.

### Describe an actor’s goals

An actor represents a role outside the system. A participant in a scenario
can play that role: `reader.participant "Jo"` names Jo as a reader. In
[Reglur’s own book](../rulebook/ReglurSpec.lean), an author can also do
everything a reader can do. Creating and editing a book both include
assembling it.

```lean
def reader : Reglur.Actor := { role := "Rulebook reader" }
def author : Reglur.Actor := { role := "Rulebook author", specializes := [reader] }

def assemble : Reglur.UseCase where
  title := "Assemble a rulebook"
  intent := "Bring the declarations together in the right chapters."
  success := [``Authoring.gather, ``Composition.placeChapters]
  requirements := [``Authoring.assemblyProblem]

def edit : Reglur.UseCase where
  title := "Edit a rulebook"
  actors := [author]
  includes := [assemble]
  intent := "Review the effect of a change before I share the revised book."
  requirements := [``Publication.English.previewRows]
```

Define each goal separately so Lean can supply its declaration name.
List the main goals in `declare_rulebook` with `useCases := [edit]`.
Reglur follows `includes` and publishes `assemble` once. Shared behaviour
can have no direct actor. Several actors can participate in one goal.

The [use case overview](https://redoz.github.io/reglur/#use-cases) shows
each actor and goal once. Solid lines connect actors to their own goals.
A hollow triangle points to the role whose goals they inherit. Dashed
arrows point to included goals and to the bases of extensions.

Hover over a goal or focus it with the keyboard to read its full title,
actors, intent, requirements and scenarios. Select the goal to keep the details open,
or to jump to its entry in the PDF. Select an actor in HTML to see its
goals, including inherited ones.

Select the background or the expand button to use the same full-screen
viewer as the domain model. Drag to pan, pinch or scroll to zoom, and
press Escape to return to the book.

Use `includes` for required behaviour. For conditional behaviour, name an
extension point on the base, for example `extensionPoints := ["the comparison result"]`
on `verify`. On the extension, write
`extendsAt := [⟨verify, "the comparison result", "the replies differ"⟩]`.
Include the extension in the book. Its arrow points to the base.

`rulebook.check` and publication check the extension point and require a
nonblank condition. Conditions describe when an extension applies. They
do not execute a branch, grant permission, or count as evidence.

### Connect a goal to its scenarios

Start with `intent` alone. As the promises become precise, link the rules
and laws that express them. Here is the learner’s goal in
[Courses](../rulebook/Courses/Scenarios.lean), followed by a short example:

```lean
open Enrolment

def enrol : Reglur.UseCase where
  title := "Enrol in a course"
  actors := [learner]
  intent := "Use my invitation to join the course my team paid for."
  preconditions := [``eligible]
  success := [``enrolled]
  guarantees := [``refused, ``exclusive, ``retained]

@[scenario]
def join : Scenario.Example where
  title := "Jo claims the last seat"
  illustrates := [``enrol, ``enrolled]
  steps := do
    paidOrder
    expect (← invite "Jo") = .invited 1
    expect (← claim (seat := 1) (code := 1)) = .enrolled 1
```

`preconditions` describe what success requires. `success` describes the
result. `guarantees` apply even on refusal. Use `requirements` for other
rules and laws. Each name must identify a requirement in this book. Select
the checks separately in `laws`, as [Courses does](../rulebook/Courses.lean).
This lets a refusal illustrate the goal without assuming its preconditions.

A scenario can illustrate several goals and requirements. List each one
explicitly. A link to `enrol` alone would give `enrolled` no evidence.
Reglur gathers the linked scenarios under each goal and lists the actions
and events in their recorded steps, including simultaneous requests. Setup
stays out of those lists. Use cases leave the driver vocabulary unchanged.

To migrate an older `behaviour` list, move its rules and laws into the
appropriate fields above and name the goal in each scenario’s `illustrates`.
Remove action and event names. An existing `Scenario Unit` can use
`@[scenario "Jo claims the last seat", illustrates [enrol, enrolled]]`
with its original `do` block.

### Build a scenario

Open [Scenarios → Build a scenario](https://redoz.github.io/reglur/appointments.html#builder).
Choose **What can happen at 09:00?** as the starting point.
Select **Jane requests 09:00 tomorrow**, **One hour passes**, then
**Jane asks to cancel booking 1**. Jane receives a reminder and can still
cancel. Repeat with today's appointment. This time the appointment has started.

The scenario builder starts empty. Select a possible request or event to add one
step. **Change step** takes you back to that choice and removes everything
that followed it. **Start over** clears the path. **Show coverage** marks
the alternatives that written scenarios illustrate.

When the path can end, choose **Copy Lean scenario**. **Preview Lean**
shows the same draft. Place it in the scenario namespace with `open Reglur.Scenario`.
It uses the same notation as `reach` and checks the final expected response.
Review the model's answer before retaining it as a requirement. Generating
a draft does not add a scenario to the book or run the SUT.

Each starting point keeps its own choices while the page is open.
**View possible paths** shows alternatives (`alt`), optional continuations
(`opt`) and repeated input selection (`loop`). The builder covers selected
inputs up to the stated depth. A missing choice does not mean a request is
forbidden.

### Supply starting points

Start with inputs, not a script. `Process.explore` takes a title and a
function that selects requests from the current state. For example:

```lean
def cancellation : Reglur.Process Model Action Returned :=
  .explore "Who can cancel?" fun model =>
    [("Jane requests 09:00 today", .book "Jane" (halfHourAt 9 0))] ++
    model.bookings.flatMap fun b =>
      [("Jane asks to cancel", .cancel "Jane" b.number),
       ("Omar asks to cancel", .cancel "Omar" b.number)]
```

Set `processes := [cancellation]` alongside `participants` in `declare_rulebook`.
Each pair supplies a reader-facing label and a typed action. Use the model
to refer to values such as the booking number. Let the existing handlers
decide the responses and announcements. Reglur checks every displayed branch
against the selected laws when publishing either edition.

The same booking request may succeed or be refused. After cancellation the
slot becomes available again. None of those results need to appear in the
input selection. Include requests that may be refused.

Use an explicit flow for an additional condition on a journey. For instance,
to follow the first opening offered, the next request must use that opening:

```lean
def firstOffer : Reglur.Process Model Action Returned where
  title := "Book the first opening"
  flow := .request "Search" (.search today 30 opens) fun
    | .offered (slot :: _) => .step "Jane requests the first opening" (.book "Jane" slot)
    | _ => .finish
```

Compose flows with `either`, `andThen`, `optional` and `many`. A `step`
performs one action. A `request` uses its expected response to choose the
next flow. `inputs` offers one selection from the current state; `explore`
repeats it zero or more times. Avoid offering the same action with the same
inputs twice at one fork.

`rulebook.accepts process actions` checks whether a list of typed actions
forms a complete path. The `processDepth` field in `declare_rulebook`
limits only the published exploration (default: four steps). A path can
continue beyond that depth. `processBudget` limits the total number of
choices across all published processes (default: 10,000). Two choices at
each of three levels cost 2 + 4 + 8 = 14. If a fork does not fit, publication
fails instead of hiding choices. Reduce the depth or the input set, or
increase the budget for a larger report. Neither limit affects acceptance.

**No example** means no written scenario starts with those exact actions and
inputs in that order. Select an example to highlight its longest matching
prefix. A simultaneous group ends the match. The diagram does not generate
driver runs or claim to cover inputs outside the declared choices.

## The author's side, in Lean

### 1. The model

The model is the rules' own record of what the system under test (SUT) should
be remembering. It is a plain value in Lean. The SUT is the real thing, and
the model never touches it.

The value after each `:=` is what a fresh model has. Each scenario starts from
a fresh model of its own, and nothing of it is shared with any other scenario.

```lean
structure Model where
  stock   : List Nat := prices.map fun _ => 0   -- how many items are left in each slot
  coins   : Coins    := noCoins   -- the coins in its tubes; inserted coins go straight in
  credit  : Nat      := 0         -- what the customer has inserted and not yet spent or got back
  takings : Nat      := 0         -- what has been sold since the coins were last collected
deriving Repr, DecidableEq
```

### 2. What an action hands back and announces

Ordinary Lean types. `Outcome` puts the three results of an action together:
what it hands back, what it announces, and the model it leaves.

```lean
inductive Returned where
  | accepted                    -- done, with nothing to hand back
  | vended (change : Coins)     -- the product, and this change
  | refunded (coins : Coins)    -- the customer's credit, as these coins
  | collected (coins : Coins)   -- all of the machine's coins, for the operator
  | refused (reason : Refusal)
deriving Repr, DecidableEq

inductive Notice where
  | sold (slot : Nat)
  | soldOut (slot : Nat)             -- the last item in the slot has just gone
  | exactChangeLight (on : Bool)     -- the light has just gone on or off
deriving Repr, DecidableEq

abbrev Outcome := Reglur.Outcome Model Returned Notice
```

### 3. Fixtures, actions and events

Choose by what the step means in the specification:

| Declaration | Meaning | Example |
|---|---|---|
| `@[fixture]` | Establish a starting condition | An account with €100 already exists. |
| `@[action]` | Someone makes a request | A customer requests a withdrawal. |
| `@[event]` | Something happens without a requester | An hour passes. |

An expectation checks a result. It never advances the model or calls the driver.

#### Actions

An action says what we can ask the system to do. Declare its inputs as a
Lean structure. In the [withdrawal example](../tests/ReglurTests/Fixtures.lean),
the customer supplies the amount. The balance comes from the account.

```lean
@[action "withdraw {amount}"]
structure Withdraw where
  amount : Nat
```

The name `Withdraw` gives the scenario step `withdraw` (lowercase first
letter). The fields become named inputs for scenarios and drivers. The
optional title uses those names in reports.

Write the [rules](declarative-rules.md) against that request and the
balance before it. In this example `account` observes the whole model
and there are no announcements. The two rules determine the reply and
the new balance. Ask Lean to [derive the decision](deriving-handlers.md):

```lean
def withdrawals := rules_for% [refuseOverdraft, payWithdrawal]

@[decision "The balance and requested amount determine the reply and the remaining balance."]
def payment : Reglur.Decision withdrawals := by derive_decision

def withdrawal := account.context fun request before => Withdrawal.mk request before.balance

@[handler]
def Model.pay := withdrawal.silent payment
```

After `declare_actions`, select
`withdrawal.effects withdrawals Action.input.withdraw` in `laws` to check
the actual reply and balance. The context builds the input for both uses.

`declare_actions` finds the handler by its second argument's type. Each
request needs exactly one handler by then. It can live in another file
that imports the request. The driver implements `withdraw`, independently
of what the Lean handler is called.

#### Declaring both together

The vending machine uses the shorter form. On a function, `@[action]`
declares the action and supplies its model implementation together:

```lean
/-- Buy one item from a slot. All of the credit is used up: whatever is left
after the price comes back as change. -/
@[action "select slot {slot}"]
def Model.select (model : Model) (slot : Nat) : Outcome :=
  if slot ≥ slotCount then refuse model .unknownSlot
  else if model.stockOf slot = 0 then refuse model .soldOut
  else if model.credit < priceOf slot then refuse model .insufficientCredit
  else
    match model.coins.makeChange (model.credit - priceOf slot) with
    | none => refuse model .cannotMakeChange
    | some change =>
      let after := { model with
        stock := model.stock.modify slot (· - 1),
        coins := model.coins.without change,
        takings := model.takings + priceOf slot,
        credit := 0 }
      { returned := .vended change,
        announced := [.sold slot] ++ (if after.stockOf slot = 0 then [.soldOut slot] else [])
          ++ lightChange model after,
        model := after }
```

Use explicit named inputs after the model. A default on a function input
lets the scenario omit it; the driver still receives the resulting value.
For a request structure, supply every field in the scenario call, even a
field with a structure default. A title can repeat or omit input names.
Use the exact name inside braces, without extra spaces.

#### Events

The [appointment book](https://redoz.github.io/reglur/appointments.html#E01)
models time passing as an event. The model determines which reminders
fall due. The driver determines how to advance time in the SUT.

```lean
@[event "time passes: {minutes} min"]
def Model.wait (model : Model) (minutes : Nat) : Outcome :=
  { returned := .waited,
    announced := (model.remindersDue minutes).map fun booking =>
      .reminderSent booking.number booking.customer,
    model := { model with clock := model.clock + minutes } }
```

Like an action, an event can instead use a structure and a separate `@[handler]`.
Events participate in processes, concurrent groups, replay and applicable law
checks. They can produce notifications. The reading edition lists events (E)
separately from actions (A). Changing only the tag from action to event preserves
the driver vocabulary and fingerprint.

After the last step declaration comes one line:

```lean
/-- Everything that can be done to the machine. -/
declare_actions
```

It makes the type `Action` with one case for each step, the function `perform`
that carries one out, the type `Scenario`, and a scenario call for each step.
`rulebook.stepKind` classifies each case as `.fixture`, `.action` or `.event`.

#### Setting up a scenario

Use `@[fixture]` when a scenario needs a situation without exercising the
behaviour that usually creates it. In the [withdrawal example](../tests/ReglurTests/Fixtures.lean):

```lean
@[fixture "an account with {balance}"]
def Model.givenAccount (_ : Model) (balance : Nat) : Outcome :=
  { model := { balance }, returned := .ready, announced := [] }
```

Declare it before `declare_actions`. It uses the same outcome type as the
actions. The driver implements the generated method to establish the same
situation in the SUT. Call it like any other step, outside `together`:

```lean
givenAccount (balance := 100)
let result ← withdraw (amount := 150)
expect result = .insufficientFunds
```

The runner checks setup against the model even in `laws DRIVER`. The
fixture's observations become the starting point for the next action or event.
The fixture itself earns no behaviour coverage and is skipped by outside
laws: setting the balance to 100 is not evidence that a withdrawal can
increase the balance.

### 4. Who can see what

What the SUT remembers cannot be seen from outside. An observer says what can:
it takes the model and gives what should be seen. Every driver has to report
what each observer sees on the SUT, after every step.

```lean
/-- What the customer sees on the front of the machine. -/
structure Display where
  credit          : Nat
  available       : List Bool   -- for each slot, whether it has an item left
  exactChangeOnly : Bool
deriving Repr, DecidableEq

@[observer] def display : Reglur.Observer Model Display where
  name := "the customer display"
  sees model :=
    { credit := model.credit,
      available := model.stock.map (· > 0),
      exactChangeOnly := model.exactChangeOnly }
```

Here `display` names the generated method before language-specific conversion.
`the customer display` identifies sightings. Keep each kind of name unique
within the book. An observer is regular unless you set `slow := true`.

The view can be any [vocabulary type](vocabulary.md). For example, an
observer that sees only the credit can return the number directly:

```lean
@[observer] def balance : Reglur.Observer Model Nat where
  name := "remaining credit"
  sees := (·.credit)
```

An optional view reports `null` when it sees nothing. A list of resources
gets the same persistent columns whether the observer returns the list
directly or includes it in a record.

The vending machine has two more: the service panel, and a slow one that looks
again after the machine has been saved and started from the file.

### 5. Scenarios

A scenario is one behavior. It is a `do` block: each line is a step or an
expectation.

```lean
/-- Four quarters for a 60-cent item means 40 in change. A quarter and a dime
would leave 5 that cannot be paid, so the machine gives four dimes. -/
@[scenario "change that largest coin first cannot find"]
def largestCoinFirstFails : Scenario Unit := do
  sixDimesInTheTubes
  restock (slot := 1) (count := 1)
  times 4 (insert quarter)
  let result ← select 1
  expect result = vended { nickels := 0, dimes := 4, quarters := 0 }
  expect (← announced) = [sold 1, soldOut 1]
```

This is ordinary Lean, and every name in it is one the scenario has:

* A step on a line of its own, such as `restock ...`, is carried out and gives
  back nothing.
* A step that is asked gives back what its action handed back:
  `let result ← select 1`. It can be taken apart on the spot, with what to do
  if it is something else: `let .vended change ← select 1 | fail "not vended"`.
* `(← announced)` is what the latest action announced.
* `(← see display)` is what that observer sees right now, as in
  `expect (← see display).credit = 0`.

`expect` checks a condition and stops the scenario when it does not hold. It
is there for the report: a failure names the line, shows the condition as
written, and for `a = b` shows both values.

Where a step takes more than one input, name them, as in
`restock (slot := 1) (count := 1)`. The names are the ones the rule gave its
inputs, and they can come in any order. Lean does not insist on this, so it is
a habit to keep rather than a rule the tool checks.

A setup that several scenarios share is an ordinary definition:

```lean
def sixDimesInTheTubes : Scenario Unit := do
  restock (slot := 1) (count := 1)
  times 6 (insert dime)
  select 1
```

The build runs every scenario against the rules. When the rules do not meet an
expectation, the build fails at that scenario:

```text
error: the rules do not meet the scenario "a wrong value"
after 8 steps: Probe.lean:10: expect result = vended { nickels := 0, dimes := 1, quarters := 0 }
  expected:       Vending.Returned.vended { nickels := 0, dimes := 1, quarters := 0 }
  the rules give: Vending.Returned.vended { nickels := 0, dimes := 0, quarters := 0 }
```

A person has to read the scenarios: they are the check that the rules say what
was meant.

### 6. Laws

A law is a statement about every value the model can have and every action,
with a proof that Lean checks. This is the part that needs real Lean.

```lean
/-- No action can turn a sound machine into a broken one. So every coin in the
machine is always either the customer's credit or takings. -/
theorem stays_sound (model : Model) (action : Action) (h : model.Sound) :
    (perform model action).model.Sound := by
```

### 7. The rulebook

```lean
declare_rulebook "vending machine" where
  pickAction := pickNextAction
  randomScenarios := 100
```

This gathers the actions, the observers and the scenarios into a definition
called `rulebook`. `Main.lean` gives it a command line:

```powershell
lake build                                          # check the scenarios and every proof
lake exe vending list                               # show every scenario
lake exe vending vocabulary vending.rulebook.json   # write out what a driver needs to know
```

## The implementer's side, in C#

A driver carries out each action on the real SUT and reports what each
observer sees. It never judges anything: the runner does the comparing.

The project references the runtime, the generator and the vocabulary file:

```xml
<ItemGroup>
  <ProjectReference Include="..\Vending\Vending.csproj" />
  <ProjectReference Include="..\..\..\..\drivers\dotnet\Reglur.Driver\Reglur.Driver.csproj" />
  <ProjectReference Include="..\..\..\..\drivers\dotnet\Reglur.Driver.Generator\Reglur.Driver.Generator.csproj"
                    OutputItemType="Analyzer" ReferenceOutputAssembly="false" />
  <AdditionalFiles Include="..\..\vending.rulebook.json" />
</ItemGroup>
```

From the file the generator writes the rulebook's types and an abstract class
`Driver`, with one method to write for each action and each observer. The
driver's author derives from it:

```csharp
internal sealed class MachineDriver : Rulebook.Driver
{
    private readonly VendingMachine _machine = new();

    public MachineDriver() => _machine.Announced += notice => Announce(ToRulebook(notice));

    protected override Rulebook.Returned Insert(Rulebook.Coin coin) => ToRulebook(_machine.Insert(ToMachine(coin)));

    protected override Rulebook.Returned Select(int slot) => ToRulebook(_machine.Select(slot));

    protected override Rulebook.Display Display() => DisplayOf(_machine);

    // ... the other actions and observers, and the translations between the
    // rulebook's types and the machine's own
}
```

```csharp
return Driver.Serve(_ => new MachineDriver());
```

When the rulebook gains an action or an observer, or an observer gains a
value, the driver stops compiling until it is written.

## The implementer's side, in Rust

The same vocabulary file, read by a macro. The driver depends on one crate,
which needs nothing else:

```toml
[dependencies]
reglur-driver = { path = "../../../../drivers/rust/reglur-driver" }
vending = { path = "../vending" }
```

The macro writes the rulebook's types and a trait `Driver` in which every
action and every observer is a required method:

```rust
reglur_driver::rulebook!("../../vending.rulebook.json");

fn main() -> ExitCode {
    serve(|_run| Machine(VendingMachine::new()))
}

struct Machine(VendingMachine);

impl Driver for Machine {
    fn select(&mut self, slot: u32) -> Returned {
        match self.0.select(slot as usize) {
            Ok(change) => Returned::Vended {
                change: coins(change),
            },
            Err(reason) => refused(reason),
        }
    }

    fn display(&mut self) -> Display {
        display_of(&self.0)
    }

    fn announced(&mut self) -> Vec<Notice> {
        self.0.take_notices().into_iter().map(notice).collect()
    }

    // ... the other actions and observers
}
```

The Rust machine is not a copy of the C# one. Its methods give back
`Result<Coins, Refusal>` where the C# gives back a union, it keeps its
announcements in a queue where the C# raises events, and it finds change with
one loop where the C# uses two. The driver is where each is fitted to the one
rulebook.

## Running it

```powershell
dotnet build examples\vending\csharp\Vending.Driver
cargo build --manifest-path examples\vending\rust\driver\Cargo.toml
cd examples\vending
lake exe vending run --jobs 4 csharp\Vending.Driver\bin\Debug\net11.0\Vending.Driver.exe
lake exe vending run --jobs 4 rust\driver\target\debug\vending-driver.exe
```

Both print:

```text
rulebook "vending machine": 111 scenarios, 111 passed, 0 failed, 2036 steps carried out (1s)
```

A driver built from an older vocabulary file is refused before anything runs:

```text
the run was cut short: the driver was built from another vocabulary (its fingerprint is "1234", the rulebook's is "6909313956052799253"): write the vocabulary out again and rebuild the driver
```

With either machine's change-making swapped for "largest coin first", the
run fails, on the scenario written for it and on two of the random ones:

```text
FAIL  change that largest coin first cannot find   (run k7f3q2-004)
      step 14 of 14: select slot 1
      what it handed back
        the rulebook says: {"vended":{"change":{"dimes":4,"nickels":0,"quarters":0}}}
        the SUT shows:     {"refused":{"reason":"cannotMakeChange"}}

rulebook "vending machine": 111 scenarios, 108 passed, 3 failed, 2005 steps carried out (1s)
```

With an observer reporting a wrong value:

```text
FAIL  change that largest coin first cannot find   (run k7f3q2-004)
      step 14 of 14: select slot 1
      takings, as seen by the service panel
        the rulebook says: 120
        the SUT shows:     121
```

## Finding what the scenarios miss

A rulebook can hand back, announce and show a known set of things: each
refusal, each kind of result, each notice, a light on and off, a list empty
and not. `reach` says which of them the written scenarios get to, and
searches for the rest:

```powershell
lake exe vending reach
```

```text
rulebook "vending machine": 33 things to reach
  29 reached by the written scenarios
  0 more found by searching 5000 models
  4 not found

Not found. Either the rules cannot do it, or the search did not go far enough:
  the customer display: available is empty
  the service panel: stock is empty
  after a power cut: display.available is empty
  after a power cut: servicePanel.stock is empty
```

Here the four are things the rules cannot do: the machine always has four
slots, so those lists are never empty.

The search runs against the rules alone, with no SUT. It starts from a fresh
model and tries the actions the rulebook's own picker suggests, nearest first,
so what it finds is the shortest way there. Near the start it also tries each
action many times in a row, which is how it gets to a coin tube that is full after
ten coins. Each find is written out as a scenario. With
`--everything` it searches as if no scenario had been written, and for the
vending machine one of the thirteen it writes is:

```lean
/-- Found by `reach`. It reaches:

* handed back: refused
* handed back: refused.reason is tubeFull -/
@[scenario "reaches handed back: refused"]
def reachesHandedBackRefused : Scenario Unit := do
  times 10 (insert .nickel)
  let result ← insert .nickel
  expect result = .refused .tubeFull

```

The text is ready to paste into the scenarios file. The expectation at the end
is what the rules hand back, so it proves nothing about the rules. It is there
for a person to read and say "yes, that is what I meant", and from then on it
runs against the SUT like any other scenario.

By default, `reach` looks at what is handed back, announced and shown.
To distinguish two transitions that give the same answer, declare
[goals for their behaviour](conformance.md#search-for-behaviour).

### Searching the SUT's own code

The code that most needs exercising is the SUT's, and only the SUT can say
which of it ran. A driver can be built so that its SUT carries probes. Then
every answer names the places in the SUT's code that ran for the first time,
and `reach --with` uses that:

```powershell
dotnet build csharp\Vending.Driver -p:ReglurProbes=true
lake exe vending reach --with csharp\Vending.Driver\bin\Debug\net11.0\Vending.Driver.exe
```

```text
rulebook "vending machine": places reached in the SUT's code
  135 by the 11 written scenarios
  0 more by the 100 random scenarios
  0 more by the 13 lists of actions that the search of the rules suggests
  0 more by searching further, in 300 tries
```

It runs four things in turn, so that what each adds can be seen: the written
scenarios, the random ones, the lists of actions that the search of the rules
came up with, and then a search of its own, which keeps whatever reached
something new and adds more actions to it. Every step is checked against the
rules as in any run. So a list of actions that makes the SUT disagree with
the rules is found on the way, and is written out as the scenario that
reproduces it.

The machine has 141 places in the code that people wrote. The six never
reached are the ones `docs/coverage.md` accounts for: a property nothing
uses, a refusal that a law proves cannot happen, change for an amount the
rulebook has no way to ask for, and the two ways of turning away a damaged
file, which the rulebook says it does not describe.

With `--everything`, as if no scenario had been written:

```text
rulebook "vending machine": places reached in the SUT's code
  0 by the 0 written scenarios
  134 more by the 100 random scenarios
  1 more by the 13 lists of actions that the search of the rules suggests
  0 more by searching further, in 100 tries
```

and the one more comes with its scenario:

```lean
/-- Found by `reach`. It reaches:

* the SUT's code at Vending:examples/vending/csharp/Vending/VendingMachine.cs:61:13 -/
@[scenario "reaches the SUT's code at Vending:examples/vending/csharp/Vending/VendingMachine.cs:61:13"]
def reachesTheSUTSCodeAtVendingExamplesVendingCsharpVendingVendingMachineCs6113 : Scenario Unit := do
  times 10 (insert .nickel)
  let result ← insert .nickel
  expect result = .refused .tubeFull
```

So for this SUT the rules were the better guide: the search of its own found
nothing that the rules' search had not pointed at. `--places FILE` writes
every place reached, one to a line.

For a C# driver the probes are the compiler's own. The driver's project marks
which project it refers to is the SUT, and the SUT's project needs no change:

```xml
<ProjectReference Include="..\Vending\Vending.csproj" ReglurSut="true" />
<Import Project="..\..\..\..\drivers\dotnet\Reglur.Driver.Probes\Reglur.Probes.targets" />
```

A plain `dotnet build` gives a driver without probes again. Files ending
in `.g.cs` are left out. Rust drivers cannot do this yet.

The compiler maps each location to `project:path:line:column`. Give
projects with the same name distinct `ReglurProjectId` values. Paths use
forward slashes from the Git root, falling back to the project directory.
For a source archive, a linked worktree or a build with shared sources, pass
`-p:ReglurRepositoryRoot=...` with the full path of their common root.
Older assemblies and files outside the mapped tree retain just the file
name and position.

To compare hits with the available locations, set `REGLUR_PROBE_INVENTORY`
to a separate output file. Use one file per driver process. The inventory
covers the instrumented assemblies loaded during that conversation and
includes locations that never ran. `--places` lists the hits credited by
the runner across the search.

```powershell
$env:REGLUR_PROBE_INVENTORY = "$PWD/inventory.txt"
try {
    lake exe vending reach --places hits.txt --with csharp\Vending.Driver\bin\Debug\net11.0\Vending.Driver.exe
} finally {
    Remove-Item Env:REGLUR_PROBE_INVENTORY
}
```

If a driver starts another .NET process to exercise the SUT, let it inherit
the environment. In that child host, wrap the work in this scope:

```csharp
using var probes = Reglur.Driver.DriverHost.CaptureChildProbes();
```

Wait for the child to exit before returning from the step. When inventory
collection is enabled, disposing the scope writes the child's inventory
and hits. The driver merges completed reports at the next step boundary.
A killed child may leave no report. A separately running service such as
the appointments API is outside this collection.

## A SUT that others are using

The vending driver makes a new machine for every scenario, inside its own
process. A service is not like that: there is one of it, it is already
running, and other runs are using it at the same moment. The appointments
example in `examples/appointments/` is checked that way: one API server, and
every scenario at once.

Three things make that work, and none of them changes how a scenario reads.

### Every run has a text of its own

Each time a scenario is replayed, the runner gives that run a short text that
no other run shares, such as `l6s4v4-022`. The driver gets it at the start:

```csharp
return Driver.Serve(run => new CalendarDriver(server, run));
```

What that line makes is the driver's world for the run: the way to reach the
SUT, whatever helpers the driver needs, and the run's text. The SUT was
started once and is shared. The world is made again for every run.

The driver uses the world to claim what the scenario needs for itself. Here
that is a calendar of its own, made at the start. Every request also carries
the run's text, so that the run can be found in the API's logs:

```csharp
public CalendarDriver(Uri server, Run run)
{
    _http = new HttpClient(Connections, disposeHandler: false) { BaseAddress = server };
    _http.DefaultRequestHeaders.Add("X-Run", run.Id);

    var (status, created) = Call(HttpMethod.Post, "calendars");
    _calendar = ...   // the calendar this run has to itself
}
```

Here the API picks the calendar's name. Where the driver has to make a name
up itself, `run.Name("calendar")` gives one with the run's text in it, which
no other run will make.

So the scenario's model describes that one calendar, not everything the
server holds. A failure report shows the run's text, and that is what to
search the SUT's logs for.

A stub for an outside service, such as a WireMock server standing in for a
payment provider, is reached the same way: the client for it lives in the
driver's world. What the stubbed service does is behavior, so it belongs in
the rulebook. "The payment provider declines the next charge" is an action,
which the driver carries out by setting a stub that applies to this run only.
"What was sent to the provider" is an observer, which the driver reads from
the stub's log of requests for this run.

### Names the scenario chooses

A scenario says "Jane". On a shared SUT, Jane in one run must not be the same
customer as Jane in another. The rulebook says so by giving the name the type
`Reglur.OwnName "customer"` instead of `String`:

```lean
/-- A customer's name. Each run of a scenario has customers of its own. -/
abbrev Customer := Reglur.OwnName "customer"
```

Scenarios go on writing plain text:

```lean
book (as := "Jane") (slot := halfHourAt 9 0)
```

The runner adds the run's text on the way out, so the driver and the SUT see
`Jane-l6s4v4-022`. Wherever the rules expect "Jane" in what comes back, the
runner expects exactly that name. The driver passes the text through
untouched and does nothing else:

```csharp
request.Headers.Add("X-Customer", customer);   // already "Jane-l6s4v4-022"
```

To a driver such a name is ordinary text, a `string` in C# and a `String` in
Rust, and in the vocabulary file its type is `"string"`.

A name that is not marked this way travels as written, and two runs that both
say "Jane" would then mean the same customer. Marking the type is what keeps
runs apart. The driver's author no longer has to remember.

### Names the SUT chooses

On a shared server the first booking in a calendar is not number 1. The server
picks the number, and nobody can say in advance what it will be. The rulebook
says so by making the number a handle:

```lean
/-- A booking's number. The system picks it, so the rules cannot know what it
will be. They count instead: the first booking made is 1, the next is 2. The
runner works out which of the system's numbers goes with which. -/
abbrev BookingNumber := Reglur.Handle "booking"
```

A scenario takes the number from the booking, and uses it later:

```lean
@[scenario "only the customer who made a booking can cancel it"]
def notYourBooking : Scenario Unit := do
  let .booked janes ← book (as := "Jane") (slot := halfHourAt 9 0) | fail "not booked"
  let result ← cancel (as := "Omar") (number := janes)
  expect result = refused notYours
```

Where a number is written out, as in `expect result = booked 1`, it says which
booking of the scenario it is: the first.

The runner does the translating. When the rules hand back booking 1 for the
first time and the SUT hands back `bk_2c2600faf94a000043`, the runner pairs
the two. From then on a `cancel` of that booking is sent as that text, and
wherever the rules expect booking 1 the SUT has to show that text. The driver
only ever sees the SUT's own names, as text. Two bookings with one name, or a
booking whose name changes, is a failure like any other.

A handle the SUT never named, such as the number of a booking that was never
made, is sent as text starting with `?`, like `?booking-7`. The driver asks
the SUT about it as about any name it does not know.

### What it found

The API was written from a description in prose, by someone who had not seen
the rulebook. The first run:

```text
FAIL  a reminder goes out a day before the appointment   (run l6s4v4-022)
      step 3 of 4: wait 1 minutes
      what it announced
        the rulebook says: [{"reminderSent":{"customer":"Jane","number":"bk_2c2600faf94a000043"}}]
        the SUT shows:     []

rulebook "appointments": 125 scenarios, 123 passed, 2 failed, 2024 steps carried out (5s)
```

The prose said a reminder goes out "when the clock passes" the moment a day
before the appointment. The API sent it once the clock had gone beyond that
moment. The rules send it when the clock reaches it. One of the random
scenarios found the same thing. After the fix:

```powershell
cd examples\appointments
.\run.ps1 -Jobs 32
```

```text
rulebook "appointments": 125 scenarios, 125 passed, 0 failed, 2025 steps carried out (7s)
```

### At the same moment

Everything so far does one thing at a time. `together` does several:

```lean
/-- One of them gets the slot and the other is refused. Never both, and never
neither. -/
@[scenario "two customers want the same slot at the same moment"]
def sameSlotAtOnce : Scenario Unit := do
  together do
    book (as := "Jane") (slot := halfHourAt 9 0)
    book (as := "Omar") (slot := halfHourAt 9 0)
  expect (← see calendar).bookings.length = 1
  expect (← see frontDesk).bookedMinutes = 30
```

The rules stay as they are: each action still happens on its own. What
`together` adds is that nobody says which comes first.

* **In the build,** the scenario is checked once for every model the steps
  could have left, whichever order they happened in, and each expectation
  after `together` has to hold in all of them. One that holds in only some
  fails, and the message names an order that breaks it.
* **In a run,** the driver sends the actions to the SUT at the same moment,
  each on a thread of its own. The runner then looks for the orders in which
  the rules give what the SUT shows: what each action handed back, what was
  announced, and what every observer sees afterwards. There has to be one.
  From then on the runner goes by the orders it found.

Any number of steps can be taken together:

```lean
@[scenario "twenty customers want the same slot at the same moment"]
def twentyAtOnce : Scenario Unit := do
  together do
    for place in List.range 20 do
      book (as := s!"customer {place + 1}") (slot := halfHourAt 9 0)
  expect (← see calendar).bookings.length = 1
```

Twenty steps can happen in more orders than anyone could list, and they are
not listed. What costs is how many different models the steps can leave on
the way. Twenty customers after one slot leave twenty: whoever came first has
it. Twenty customers after twenty different slots leave a million, since any
of them may be in already while the others are not, and that is refused with
a message saying so. The most that can be looked at is about eleven steps
that all go through. In a run it is six when each of them is given a name by
the SUT, as a booking is, because every order hands the names out
differently.

Inside `together`, steps are lines of their own. A step there cannot be asked
what it handed back, because that depends on who came first.

The API passes these as it was written. To see that they can fail, its
booking was changed to look whether the slot is free, let go of its lock, and
only then write the booking down:

```text
FAIL  two customers want the same slot at the same moment   (run ovvm0d-026)
      step 1 of 2: together: Jane books {"day":0,"length":30,"start":540} | Omar books {"day":0,"length":30,"start":540}
      what it handed back
        the rulebook says: [{"booked":{"number":"bk_30a36357fd01000040"}},{"refused":{"reason":"taken"}}]
        the SUT shows:     [{"booked":{"number":"bk_30a36357fd01000040"}},{"booked":{"number":"bk_4c5ce29e2a78000042"}}]
      in no order do the rules give what the SUT shows; the one above is the order as written

rulebook "appointments": 129 scenarios, 127 passed, 2 failed, 2030 steps carried out (6s)
```

Both customers were given the slot. The 125 scenarios that do one thing at a
time all passed with that mistake in place.

What this still does not check:

* **Races that are hard to hit.** A run sends the actions together once. The
  mistake above had a pause of 20 milliseconds between looking and writing,
  and was caught every time. With the pause taken out and the same mistake
  left in, twenty customers at once did not catch it in 40 runs: the requests
  arrive a little apart, and each is done before the next gets there. Sending
  the same steps many times over is not built.
* **Rust.** A driver made with the Rust crate carries out one action at a
  time, and says so when it is sent several.
* **Random scenarios.** They are made of single steps.
