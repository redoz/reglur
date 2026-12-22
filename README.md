# Reglur

A tool for describing how a system should behave, apart from the code that
implements it, and for checking the real one, the system under test (SUT),
against that description automatically. The descriptions are called rulebooks and are
written in [Lean](https://lean-lang.org). *Reglur* is Icelandic for "rules".

[Read Reglur's own rulebook](rulebook/reglur.html). It checks its own
declarations, assembles its chapters and asks what happens when rules
disagree. [Run the checks](rulebook/README.md) against Reglur itself.

[Diagrams as a check on the specification](docs/diagrams.md) describes
how readers should be able to follow a question from a domain field,
request or event to the requirements and evidence that answer it.

## How it works

A rulebook compiles to a command-line program, the **runner**. The runner
starts a **driver**, a small program written in the SUT's own language,
and talks to it over standard input and output, one line of JSON per message.

For every step of every scenario the runner asks its rules what should happen,
asks the driver what did happen, and compares: what the action handed back,
what it announced, and what each observer can see afterwards.

```
Build time
  the rulebook in Lean ──▶ a vocabulary file ──▶ C# source generator ──▶ the driver's types and stub
                           (no rules in it)   └▶ Rust macro          ──▶ the same, in Rust

Run time
  scenarios + rules ──▶ runner ──"do this action"──▶ driver ──▶ the SUT
  in Lean                      ◀──"this happened"───
```

A driver never learns the rules. It learns the vocabulary: which actions there
are, what can come back, and what each observer sees. `docs/vocabulary.md`
describes that file and the conversation.

`docs/concepts.md` says what each word means, sorts the checks and the ways
things go wrong, and draws the moving pieces as state charts.

Two things come out of this, and they are different in kind:

* **The laws are proved about the rules,** for every value the model can have
  and every action. They say nothing about the SUT's code.
* **The SUT is tested against the rules,** on the steps that are
  actually run.

## What a rulebook author writes

`docs/writing-a-rulebook.md` walks through the vending machine, from both
sides.

| Part | What goes there |
| --- | --- |
| The model | The rules' own record of what the SUT should be remembering. Every scenario starts from a fresh one of its own, and it never touches the SUT. |
| Actions | For each thing that can be done: what it hands back, what it announces, and the model it leaves. |
| Observers | Who can see what from outside. What the SUT remembers cannot be seen any other way. |
| Scenarios | One behavior each: steps, and what is expected. Also how to pick actions for random ones. |
| Laws | Statements that hold in every situation, with proofs. |
| `Main.lean` | Two lines that give the rulebook its command line. |

And, in the SUT's language, a driver: one method for each action and
one for each observer, in a stub that is generated from the vocabulary file.

A rulebook can be written in plain Lean. A little sugar removes the
repetition:

| Sugar | What it does | Where |
| --- | --- | --- |
| `@[action "select slot {slot}"]`, `declare_actions` | Gathers the tagged rules into `Action`, `perform`, `Scenario` and a step for each action. The text is how the action reads in a report | `Reglur/Sugar/Actions.lean` |
| `@[scenario "..."]` | Checks the scenario against the rules where it is defined, and gathers it | `Reglur/Sugar/Scenarios.lean` |
| `@[scenario "...", illustrates [replay]]`, `@[evidence "..."]` | Links examples and Lean theorems to the requirements they illustrate or prove. Selected checks link automatically. | [Evidence](docs/declarative-laws.md#following-the-evidence) |
| `expect` | States an expectation. A failure names the line and shows both values. It brings no names into reach: a step gives back its result, and `(← announced)` and `(← see display)` read the rest | `Reglur/Sugar/Scenarios.lean` |
| `@[observer]`, `declare_rulebook` | Gathers everything into `rulebook`, and works out the vocabulary | `Reglur/Sugar/Rulebook.lean` |

## Rulebooks so far

| Rulebook | Describes | Where | Drivers |
| --- | --- | --- | --- |
| [Bank transfers](examples/banking/README.md) | Euro transfers, competing refusal reasons, account closure and a proof that money is conserved | [HTML rulebook](examples/banking/banking.html) · `examples/banking/` | C# in-memory bank. `run.ps1` also checks that transferring too little is caught. |
| Vending machine | A coin-operated vending machine, written twice | `examples/vending/` | C#: `csharp/Vending.Driver/`. Rust: `rust/driver/`. Both pass. |
| Appointments | An HTTP API for booking appointments: searching, booking, cancelling your own, time passing, reminders | `examples/appointments/` | C#, over HTTP: `csharp/Appointments.Driver/`. The API in `csharp/Appointments.Api/` was written from a description in prose, without sight of the rulebook. It passes, on one server that every scenario shares. `run.ps1` does it all. |
| Raun's admission of scenarios | Which of a test run's scenarios may start, and when: the limit, shared, exclusive and pooled resources, waiting and being let past, faults, cancelling and stopping. `Admission/Laws.lean` proves that those running never clash, never exceed the limit, that nobody waits who would fit, and that only stopping or cancelling keeps a candidate from running | `examples/raun-admission/` | C#, in-process, against Raun's own `RunLoop`: `csharp/Admission.Driver/`. It needs Raun checked out beside this repository, at `..\raun-admission`, or wherever `-p:RaunRoot=` says. Passes, and keeps all 18 laws. |
| Edit history | SMIRA's undo, redo and history of edits | `examples/history/` | Rust, in `smira/crates/smira-project/examples/edit_history_driver/`. Written by hand for an earlier conversation; it has to be rebuilt on `rust/reglur-driver`. |
| Contention gate | Raun's admission of scenarios to contended resources | `raun-rulebook/verification/contention-gate/` | C#, `Driver/` in the same folder. Both the rulebook and the driver predate this version of the tool. |

## What the tool supplies

| Piece | Where | Status |
| --- | --- | --- |
| The shape of an action's result: handed back, announced, left behind | `Reglur/Outcome.lean` | built |
| Scenarios, as `do` blocks that run against the rules and leave a script | `Reglur/Scenario.lean`, `Reglur/Script.lean` | built |
| Observers | `Reglur/Observer.lean` | built |
| Picking at random, repeatably | `Reglur/Gen.lean` | built |
| The rulebook declaration | `Reglur/Definition.lean` | built |
| The messages between runner and driver | `Reglur/Wire.lean` | built |
| `together`: steps sent at the same moment, right if they match any order the rules allow | `Reglur/Scenario.lean`, `Reglur/Runner.lean` | built, for C# drivers |
| Handles: names the SUT chooses, such as a booking's number, paired with the rules' own by the runner | `Reglur/Handle.lean` | built |
| Own names: names the scenario chooses, such as a customer's, marked with the type `Reglur.OwnName`. The runner adds the run's text to them, so runs on a shared SUT stay apart and the driver does nothing | `Reglur/OwnName.lean` | built |
| A text of its own for every run of a scenario, for making names on a shared SUT and for finding the run in its logs | `Reglur/Tool.lean` | built |
| Running scripts against a driver and comparing, with limits on how long it waits | `Reglur/Runner.lean` | built |
| The command line: `list`, `run` and `vocabulary` | `Reglur/Tool.lean` | built |
| The sugar | `Reglur/Sugar/` | built |
| The vocabulary file | `Reglur/Sugar/Vocabulary.lean` | built |
| The C# runtime and source generator | `dotnet/` | built |
| The Rust runtime and macro | `rust/` | built |
| The same for TypeScript | | not built |
| Finding scenarios for what the written ones do not reach | `Reglur/Reach.lean` | built, for what is handed back, announced and shown |
| The same search against the SUT's own code, which says what was reached | `Reglur/Explore.lean`, `dotnet/Reglur.Driver.Probes/` | built for C# drivers whose SUT runs in the driver's process |
| Finding a shorter scenario when a random one fails | | not built |
| Reporting what the scenarios cover | | not built. `docs/coverage.md` has one experiment, run by hand |

`Reglur/Syntax.lean` is an earlier experiment in writing an action's rule line
by line. Nothing imports it.

## Commands

Lean is installed through [elan](https://github.com/leanprover/elan). In a
rulebook's folder:

```powershell
lake build                                    # check the scenarios and every proof
lake exe <rulebook> list                      # show every scenario
lake exe <rulebook> laws                      # hold the rules to the laws stated over what can be seen
lake exe <rulebook> laws <driver>             # hold the SUT to those laws, without comparing answers
lake exe <rulebook> reach                     # find scenarios for what the written ones miss
lake exe <rulebook> reach --with <driver>     # the same, by what code the SUT says it reached
lake exe <rulebook> vocabulary <file>         # write out what a driver needs to know
lake exe <rulebook> vocabulary --check <file> # fail if that file is out of date
lake exe <rulebook> run <driver>              # run every scenario against a driver program
```

`run` exits with 0 when every scenario passes, 1 when one fails, and 2 when the
run could not be carried out or some scenario could not be finished. `--only
TEXT` runs the scenarios whose name contains the text. `--jobs N` starts N
drivers and shares the scenarios out between them.

The runner does not wait for ever. These are real seconds, not the rulebook's
own time:

| Option | Limit on | Default |
| --- | --- | --- |
| `--step-seconds N` | one step's answer | 60 |
| `--scenario-seconds N` | one scenario | 600 |
| `--run-seconds N` | the whole run | none |

When a limit runs out the driver is stopped, the scenario is reported as cut
short, and the next scenario gets a fresh driver. Cut short is neither passed
nor failed: it says nothing about the rules. After three in a row the rest are
left and counted as not run.

For the vending machine, from the repository's root:

```powershell
dotnet build examples\vending\csharp\Vending.Driver
cargo build --manifest-path examples\vending\rust\driver\Cargo.toml
cd examples\vending
lake exe vending run --jobs 4 csharp\Vending.Driver\bin\Debug\net11.0\Vending.Driver.exe
lake exe vending run --jobs 4 rust\driver\target\debug\vending-driver.exe
```

The tool's own tests:

```powershell
lake build                                    # in tests\: the sugar, and what it says when misused
dotnet run --project dotnet\Reglur.Driver.Tests
cargo test --manifest-path rust\reglur-driver\Cargo.toml
cargo test --manifest-path rust\reglur-driver-macros\Cargo.toml
```
