# Plan: from rulebook to drivers in two languages

Status as of the last edit is at the bottom. Decisions marked *open* are mine
and are meant to be argued with.

## Goal

An author describes how a system should behave in Lean, in a way that
needs little Lean. The same description is then checked against real
implementations in several languages. The vending machine is the worked
example, implemented in C# and in Rust.

## The pieces

```
Build time
  the rulebook in Lean ──▶ vending.rulebook.json ──▶ C# source generator ──▶ the driver's types and stub
                           (the vocabulary only)  └▶ Rust macro          ──▶ the same, in Rust

Run time
  scenarios + rules ──▶ runner ──"do this action"──▶ driver ──▶ the SUT
  in Lean                      ◀──"this happened"───
```

| Piece | Where | Written by |
| --- | --- | --- |
| The core: scenarios, observers, the rulebook, the runner | `Reglur/` | us |
| The sugar over the core | `Reglur/` | us |
| A rulebook | `examples/vending/Vending/` | the author |
| The vocabulary file | `examples/vending/vending.rulebook.json` | written by `lake exe vending vocabulary` |
| The C# runtime and source generator | `drivers/dotnet/` | us |
| The Rust runtime and macro | `drivers/rust/` | us |
| A driver | `examples/vending/csharp/Vending.Driver/`, `examples/vending/rust/driver/` | the implementer |

## Decisions

1. **The core is plain Lean.** A scenario is a `do` block in the `Scenario`
   monad. It runs against the rules alone, which checks its expectations and
   leaves a script. The runner replays scripts on the system under test (SUT).
2. **Sugar is added only where the plain version hurts,** and stays Lean-like:
   attributes on ordinary definitions, and a new word only where Lean has no
   way to say it. Everything the sugar does can still be written by hand.
3. **What the SUT remembers cannot be seen from outside.** Observers say what
   can, the rulebook owns them, and a scenario's expectations look through
   them.
4. **A fresh model is the model with every field at its default value.**
5. **The drivers learn the vocabulary, never the rules.** Lean exports it as
   JSON. A source generator in each language's package turns it into types and
   a stub in which a new action is a compile error until it is implemented.
6. **JSON on the wire, lines on standard input and output.** No protobuf.
7. **The vocabulary file is checked in.** The runner and the driver compare
   fingerprints of it when they start, so a stale driver is refused.
8. **Every step of a scenario goes through the real SUT.** No
   setting the SUT up by some other way, for now.

## The sugar

| What hurts in plain Lean | Sugar |
| --- | --- |
| Each action is written three times: the rule, the case in `Action`, the step | `@[action]` on the rule, then `declare_actions` |
| `abbrev Scenario := Reglur.Scenario Model Action Returned Notice` | made by `declare_actions` |
| A scenario's name lives in a list, apart from its body | `@[scenario "..."]` |
| The build check is a line the author must remember | each scenario is checked where it is defined |
| `expectEqual result (vended noCoins)` says only that it failed, not where | `expect result = vended noCoins` names the line and shows both values |
| The rulebook lists scenarios and observers by hand | `declare_rulebook` gathers them |
| A failing step is shown as the JSON that was sent | a title: `@[action "select slot {slot}"]` |
| `deriving instance Lean.ToJson for` nine types | `declare_rulebook` derives what is missing |

*Open:* the names of the two commands. *Open:* whether actions should also get
line-by-line rule syntax (`refuse ... if ...`). A first cut of that exists in
`Reglur/Syntax.lean`. It is not imported and nothing uses it.

## The vocabulary file

Our own small shape. JSON Type Definition (RFC 8927) was the candidate
standard, but it tags a choice with a field inside the object, and Lean's
derived JSON tags it from outside (`{"vended": {...}}`). Matching it would mean
replacing Lean's derived encoding with our own.

It lists the actions and their inputs, the types of what is handed back and
announced, the observers and what each sees, and every type those mention.

## Phases

Each phase ends in something that builds and runs.

1. **Sugar.** The vending rulebook written with it. Check: the build fails at
   a wrong expectation, on that scenario.
2. **Vocabulary.** `lake exe vending vocabulary`, the fingerprint, the greeting
   between runner and driver.
3. **C#.** `drivers/dotnet/Reglur.Driver` (runtime), `drivers/dotnet/Reglur.Driver.Generator`
   (source generator), `examples/vending/csharp/Vending.Driver`. Check: every
   scenario passes against the real machine, and a planted "largest coin
   first" bug is caught.
4. **Rust.** The vending machine in Rust, `drivers/rust/reglur-driver`,
   `drivers/rust/reglur-driver-macros`, `examples/vending/rust/driver`. Same check.
5. **Tidy.** README, this file, the edit history example.

## Status

All five phases are done. What was checked, and how:

| Check | Result |
| --- | --- |
| The vending rulebook builds with the sugar, with its seven laws | yes |
| A wrong expectation fails the build at its scenario, showing both values | yes |
| The C# machine against the rulebook | 111 of 111 scenarios, 2036 steps |
| The Rust machine against the same rulebook | 111 of 111 scenarios, 2036 steps |
| "Largest coin first" planted in the C# machine | caught by 3 scenarios, 2 of them random |
| The same planted in the Rust machine | caught by the same 3 |
| An observer reporting a wrong value | caught, naming the observer and the value |
| A driver built from another vocabulary | refused before anything runs |
| The sugar, fourteen ways of misusing it, and six scenarios the rules do not meet | `tests/` builds |
| The C# runtime and generator | 138 tests |
| The Rust runtime and macro | 72 and 46 tests |
| `reach --everything` on the three rulebooks | 13, 15 and 6 scenarios written out, every one of which builds and meets the rules. Vending's full coin tube, which 100 random scenarios never reach, is found |
| `reach --with` on the C# vending machine, with the compiler's own probes | the 11 written scenarios reach 135 of 141 places, and the 6 left are the ones `coverage.md` explains. From nothing, random scenarios reach 134 and the rules' search the last one |
| A step that never answers: a driver made to hang, and the appointments API frozen | cut short after the limit, the driver stopped, the next scenario on a fresh one, exit 2 |
| The edit history rulebook, moved to the sugar | builds, laws still prove, same 87 scripts as before |
| Two customers booking one slot at the same moment, with the API's booking made to look first and write later | caught: both were given the slot. The 125 scenarios that do one thing at a time passed |
| An appointments API written from prose alone, against the appointments rulebook, on one shared server | 123 of 125 at first: the reminder went out a minute late. 125 of 125 after the fix, 2025 steps, also with 32 scenarios at once |

### Not done

* **Domain diagram styling, after the conformance work.** Use the expanded
  `Run` card as the reference for the view with fields hidden. Keep its serif
  heading, tinted header, square corners, and fine border. Check both themes
  and preserve entity placement, connections, zoom, and navigation when
  toggling **Show fields**.
* **The edit history's driver.** It lives in SMIRA and was written by hand for
  the earlier conversation. It has to be rebuilt on `drivers/rust/reglur-driver`.
* **The contention gate.** Its rulebook and driver live in Raun and predate
  this version of the core.
* **TypeScript.**
* **Seeing the model at the cursor, and `then?`.** Discussed, not started.
* **Scenarios with unknowns,** such as `for any slot`. Discussed, not started.

### Found on the way

* **A `do` line cannot ignore what a step gives back.** So a step gives back
  nothing on a line of its own, and what its action handed back when asked,
  as in `let result ← select 1`. One small class, `GivesBack`, lets Lean pick.
* **`expect` used to bring names into reach:** `returned`, `announced` and
  every observer, with nothing on the page binding them. That read well and
  was not Lean. Now every name in a scenario is bound in the scenario, and
  observers are read with `(← see display)`.
* **`expect` is a reserved word in a rulebook's files.** Lean's `do` blocks
  need that. The attributes' names are not reserved.
* **Lean writes a field named `x?` in a way of its own.** Such names are
  refused when the vocabulary is worked out.
* **One rulebook to a C# project.** Two vocabulary files in one project would
  write the same names twice.
* **Numbers.** A rulebook's numbers have no upper limit. The drivers use `int`
  in C# and `u32` or `i32` in Rust, and fail on a value that does not fit.
* **Random scenarios alone are not enough.** In 100 of them the "coin tube
  full" refusal is never reached. The handwritten scenario reaches it.
* **Two things were both called the world.** The rules' own record of what
  the SUT should be remembering is now the model: a plain value, fresh for
  every scenario. "World" is kept for what the driver makes for one run, the
  way to reach the SUT and its helpers, which is what the word means in Raun.
