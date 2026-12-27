# The words Reglur uses

What each thing is called, how the things relate, and the ways they can be
sorted. The last part draws the moving pieces as state charts.

The real thing a rulebook is checked against is called the system under test,
or SUT.

The examples are from `examples/vending/` and `examples/appointments/`.

## The parts

The [domain model in the rulebook](https://redoz.github.io/reglur/#concept-map)
shows the entities and relationships declared in Lean. Select **Show properties**
to see what each entity records, how many instances can be related, and how
each term is defined. Select **Hide properties** to return to the overview.

Three paths through Reglur’s own model explain how a book works:

- **Intent.** An actor pursues a goal. Its use case describes what success
  requires, what the actor gains and what the system guarantees even on
  refusal. A goal can include another goal or extend it under a condition.
  Follow its scenarios to see which actions and events occur.
- **Evidence.** A scenario illustrates a requirement. A proof establishes
  a conclusion under its assumptions. A check selects a law to evaluate.
  Follow an evaluation to the observation from a particular run and step.
  An output inspection records a separate kind of evidence.
- **Execution.** A run replays a script. The driver exercises the system
  under test and reports responses, announcements and the requested views.
  Several checks can use the same observation.

The model distinguishes declarations from their uses. A step definition
can identify an action, event or fixture. A request supplies its arguments.
A script records requests in order, including groups to execute together.
The same action can occur several times in one script.

### What the author writes

| Word | What it is | In the vending machine |
| --- | --- | --- |
| **Rulebook** | A description of how a system should behave, apart from its code | `examples/vending/` |
| **Model** | The rules' own record of what the SUT should be remembering. A plain value in Lean, which never touches the SUT. Every scenario starts from a fresh one of its own, and nothing of it is shared | `Model`: stock, coins, credit, takings |
| **Action** | One thing that can be done to the SUT, with its inputs | `select (slot)` |
| **Context** | Combines a request with the observations needed to apply the rules | A selection and the available credit |
| **Rule** | A proposition relating an input to a possible answer | Refuse a selection when the slot is empty |
| **[Decision](deriving-handlers.md)** | A function and a proof that the selected rules permit exactly its answer for every input | A decision about the reply alone leaves changes to stock open |
| **Handler** | A function from the model and the inputs to the expected outcome | `Model.select` |
| **Outcome** | The three results of an action: what it hands back, what it announces, the model it leaves | `Reglur.Outcome` |
| **Handed back** | What the one who did the action gets | `vended change`, `refused soldOut` |
| **Refusal** | Something handed back that means "no". By habit it changes nothing and announces nothing, and a law says so | `refused tubeFull` |
| **Announced** | What the SUT tells whoever is listening, in order | `sold 1`, `soldOut 1` |
| **Title** | How an action reads in a report | `"select slot {slot}"` |
| **Observer** | Someone who sees part of what the SUT remembers, from outside. The rules work out from the model what they should see. Nothing else of the SUT is compared | `display`, `servicePanel` |
| **View** | What one observer sees | `Display`: credit, available, exactChangeOnly |
| **Slow observer** | One that costs time, and is skipped during steps taken `quickly` | `afterPowerCut` |
| **Scenario** | One behavior: steps, and what is expected along the way | "change that largest coin first cannot find" |
| **Step** | A request, an event, a fixture or a group of simultaneous requests or events | `select 1`, `let result ← select 1` |
| **Expectation** | A statement of what the rules should give at that point | `expect result = vended noCoins` |
| **Setup** | Steps that several scenarios share: an ordinary definition | `sixDimesInTheTubes` |
| **Picker** | How to choose the next action of a random scenario, given the model | `pickNextAction` |
| **Law** | A requirement on an observation or a change between observations. A proof can establish it for the model. | `stays_sound` |
| **Handle** | A name the SUT chooses, which the rules cannot know in advance. The rules count them: 1, 2, 3 | none here. In appointments: a booking's number |
| **Own name** | A name the scenario chooses, which has to belong to its run alone. The runner adds the run's text to it on the way to the driver | none here. In appointments: a customer's name |
| **Sound** | What a model that makes sense looks like. Laws say actions keep it so | `Model.Sound`: the money adds up |

### What the tool makes from that

| Word | What it is | Made by |
| --- | --- | --- |
| **`Action`** | A type with one case per step declaration | `declare_actions` |
| **`perform`** | Computes the expected outcome by calling the handler | `declare_actions` |
| **Script** | The actions a scenario carried out, in order. What gets replayed | running a scenario against the rules |
| **Random scenario** | A script made by the picker from a seed. It has no expectations | the runner, each time |
| **Vocabulary** | What a driver needs to know: the actions, what can come back, what each observer sees. No rules | `lake exe <rulebook> vocabulary` |
| **Fingerprint** | A short name for a vocabulary that changes whenever it does | written into the vocabulary file |

### What is on the SUT's side

| Word | What it is |
| --- | --- |
| **System under test (SUT)** | The real thing being checked: an application, a service, a library |
| **Stub** | The types and the list of methods a driver must write, generated from the vocabulary |
| **Driver** | A program that carries out each action on the SUT and reports what each observer sees. It judges nothing |
| **World** | What the driver makes when a run starts, and keeps for that run only: the way to reach the SUT, any helpers (an HTTP client, a stub for an outside service) and the run's text. In C# it is the object given back in `Driver.Serve(run => new CalendarDriver(server, run))`, in Rust the value the closure given to `serve` returns |
| **Runtime** | The package a driver is built on: the conversation with the runner |
| **Generator** | The part of that package that turns a vocabulary file into a stub |

The model and the world are the two sides of one run. The model is in Lean:
what the rules say that run's part of the SUT should be remembering. The world
is in the driver: how that part of the SUT is reached. Each run has one of
each, neither knows of the other, and the SUT itself may be started once and
shared by every run.

### What happens in a run

| Word | What it is |
| --- | --- |
| **Runner** | The rulebook's own program. It replays scripts and does all the comparing |
| **Request, answer** | One line of JSON each way |
| **Sighting** | What one observer saw after one step |
| **Thorough step** | A step after which the slow observers are asked too |
| **Mismatch** | One place where the SUT and the rules disagree |
| **Limit** | How long the runner waits, in real time, for a step, a scenario or the whole run. The driver is told, and is stopped if it overruns |
| **Cut short** | A scenario that could not be finished. Neither passed nor failed |
| **Run** | One scenario replayed once. It has a short text of its own, such as `k7f3q2-014`, which the driver puts into the names of what it makes on the SUT, and which the failure report shows |
| **Together** | Several steps sent to the SUT at the same moment. The rules do not say which comes first, so whatever any order gives is right, and nothing else is |
| **Shared SUT** | One running SUT that many runs use at once, each on things of its own: its own calendar, its own customers. A run's model then describes that run's part of the SUT, not all of it |

## Ways of sorting things

### What is checked, when, and how strongly

| Check | What is compared | When | Covers |
| --- | --- | --- | --- |
| A law | The rules with a statement | Build | Every value the model can have, and every action |
| An expectation | The rules with what the author meant | Build | One point in one scenario |
| A step | The SUT with the rules | Run | Everything handed back, announced and seen, at that step |
| The stub | The driver with the vocabulary | The driver's build | Every action and observer must be written |
| The fingerprint | The driver with the rulebook | Start of a run | The whole vocabulary |

Laws and expectations are about the rules. Only a run is about the SUT.

### Ways it can go wrong

| What went wrong | Who is told | How |
| --- | --- | --- |
| A law breaks during a check | Whoever runs it | A counterexample, exit 1 |
| A selected law never applies | Whoever runs it | The command names the law, exit 2 unless another law broke |
| The rules do not meet a scenario | The author | The build fails at the scenario, showing both values |
| The vocabulary file is out of date | The build server | `vocabulary --check` exits with 1 |
| The rulebook gained an action or an observer | The implementer | The driver stops compiling |
| The driver was built from another vocabulary | Whoever runs it | The run is refused, exit 2 |
| The SUT disagrees with the rules | Whoever runs it | `FAIL`, with the step and both values, exit 1 |
| A step times out or announcements are unknown | Whoever runs it | `CUT SHORT`, with the step and reason, exit 2 unless a failure was found |
| A driver returns a malformed reply | Whoever runs it | That worker stops. Earlier failures still give exit 1. Otherwise exit 2. |

### Kinds of scenario

| Kind | Has expectations | Where it comes from |
| --- | --- | --- |
| Written by hand | Yes | `@[scenario "..."]` |
| Random | No | The picker and a seed |

A setup is not a scenario. It is a piece of one.

### What a run leaves unreached

From `docs/coverage.md`:

| Kind | Example |
| --- | --- |
| Not described, and the rulebook says so | A damaged save file |
| Cannot happen, and a law proves it | `cancel` refusing |
| Cannot be asked in the rulebook's words | A slot below zero |
| Not looked at by anything | `Coins.Value` |

### Scenarios that cannot be written yet

| Kind | State |
| --- | --- |
| The same scenario for several inputs | Each case is written out |
| A statement over any input, without a proof | Not started |
| Names the SUT makes up | Done: handles |
| More than one right answer of other kinds: timestamps | The driver has to hide the difference |
| Things that finish later | Not started |
| Several actors at once | Done for C# drivers: `together`. Rust drivers cannot yet |

## State charts

### The conversation, from the driver's side

```mermaid
stateDiagram-v2
    [*] --> Launched
    Launched --> Greeted: hello, answered with its own fingerprint
    Greeted --> Running: start, a new world
    Running --> Running: perform, answered with what happened
    Running --> Running: start, the old world is dropped and a new one made
    Greeted --> [*]: stop
    Running --> [*]: stop
    Greeted --> Failed: perform before any start
    Running --> Failed: the SUT or the driver throws
    Failed --> [*]: says why on standard error, exit 1
```

A driver written by hand may be started without a greeting.

### The life of a scenario

```mermaid
stateDiagram-v2
    [*] --> Written
    Written --> BuildFails: the rules do not meet an expectation
    Written --> Met: every expectation holds
    BuildFails --> Written: the author changes the scenario or the rules
    Met --> Gathered: declare_rulebook
    Gathered --> Script: run against the rules, keeping only the actions
    Script --> Replaying: the runner starts a run, and the driver makes a new world
    Replaying --> Replaying: a step, and the SUT agrees
    Replaying --> Failed: a step, and the SUT disagrees
    Replaying --> Passed: no steps left
    Passed --> [*]
    Failed --> [*]
```

A random scenario starts at Script.

### One step, in the runner

```mermaid
stateDiagram-v2
    [*] --> AskRules
    AskRules --> AskDriver: the rules give an outcome
    AskDriver --> CompareReturned: the driver answers
    AskDriver --> CutShort: no answer, or not what an answer looks like
    CompareReturned --> CompareAnnounced: same
    CompareAnnounced --> CompareSightings: same or unknown
    CompareSightings --> NextStep: observations agree and announcements are known
    CompareSightings --> CutShort: observations agree but announcements are unknown
    CompareReturned --> Mismatch: different
    CompareAnnounced --> Mismatch: different
    CompareSightings --> Mismatch: different, or an observer is missing a value
    NextStep --> [*]
    Mismatch --> [*]: this scenario has failed, the next one begins
    CutShort --> [*]: this comparison is incomplete
```

### A booking number, in the appointments rulebook

```mermaid
stateDiagram-v2
    [*] --> NotGivenOut
    NotGivenOut --> Booked: book, when it is this number's turn and the slot is free
    Booked --> Cancelled: cancel
    Cancelled --> [*]
```

A number is never given out twice, so Cancelled is the end. A law,
`stays_sound`, keeps two numbers from ever being the same.

### A customer, in the appointments rulebook

```mermaid
stateDiagram-v2
    [*] --> Looking
    Looking --> Offered: search, some openings
    Looking --> NothingToOffer: search, none
    NothingToOffer --> Looking: try another length or time
    Offered --> HasBooking: book, the slot is still free
    Offered --> Looking: book refused, someone else got there first
    HasBooking --> Looking: cancel
    HasBooking --> [*]
```

The rulebook has no customer in its model. This chart is what the scenarios
walk through: "someone else gets there first" is the arrow from Offered back
to Looking.

### The vending machine, as the customer sees it

```mermaid
stateDiagram-v2
    [*] --> NoCredit
    NoCredit --> HasCredit: insert
    HasCredit --> HasCredit: insert
    HasCredit --> HasCredit: select refused, or insert refused because a tube is full
    HasCredit --> NoCredit: select, the item and the change come out
    HasCredit --> NoCredit: cancel, the credit comes back
    NoCredit --> NoCredit: select refused, a full tube refuses the coin, or cancel with nothing to give back
```

Two laws stand behind the arrows out of HasCredit: `cancel_never_refuses`
says the cancel arrow is always there, and `change_is_exact` says the change
on the select arrow is the credit less the price.
