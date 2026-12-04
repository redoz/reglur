# What a rulebook does not reach

An experiment, run once by hand on the C# vending machine. The question: if
the system under test (SUT) runs under a coverage collector while a rulebook's scenarios
are replayed, does the code that was never reached point at the behavior the
rulebook does not describe?

For this SUT it does.

## How it was run

```powershell
cd examples\vending
dotnet-coverage collect --output vending.cobertura.xml --output-format cobertura `
  "lake exe vending run csharp\Vending.Driver\bin\Debug\net11.0\Vending.Driver.exe"
```

`dotnet-coverage` follows the runner into the driver it starts. All 111
scenarios passed, 2036 steps, in 7 seconds instead of 1.

## What was reached

| Code | Lines | Branches |
| --- | --- | --- |
| `Coins.cs` | 86% | 82% |
| `VendingMachine.cs` | 94% | 76% |

The machine's assembly as a whole shows 85% and 74%. The difference is the
JSON code that the compiler generates for saving, which nobody wrote.

## What was not reached, and why

Every line and branch of the two handwritten files that the run missed falls
into one of four kinds.

| Kind | What was missed | How we know |
| --- | --- | --- |
| **Not described, and the rulebook says so** | `Load` turning away a file that is not JSON, or that holds impossible counts | The rulebook's header: "Not described here: what happens to the machine's saved file when it is damaged" |
| **Cannot happen, and a law proves it** | `Cancel` refusing because the credit cannot be paid back | `cancel_never_refuses` in `Laws.lean` |
| **Cannot be asked in the rulebook's words** | A coin that is none of the three; a slot below zero; change for a negative amount or one that is not a multiple of 5 | The vocabulary has three coins, and its numbers start at 0 |
| **Not looked at by anything** | `Coins.Value`; `IsAvailable` for a slot that does not exist; the machine with nobody listening to its announcements | No rule, observer or driver uses them |

The first kind is the one the experiment was after, and it came out without
the tool being told anything: the code that checks a loaded file is the
largest block the run never entered.

## Telling "not described" from "not tried"

Unreached code on its own only says "never run". A branch can be unreached
because the rules do not mention the behavior, or because the rules do and no
scenario happened to get there.

The rules' side settles it. If the scenarios reached every outcome of every
rule, then whatever code of the SUT is left over is not something the rules
tell apart. For the vending machine every outcome that can happen is reached:
every refusal, every kind of result and every announcement. The "coin tube
full" refusal is reached only by a handwritten scenario. One outcome cannot
happen, the refusal in `cancel`, and that is the one a law rules out.

So the reading is:

| The rules' outcomes | The SUT's branches | Meaning |
| --- | --- | --- |
| Some never reached | | The scenarios have a gap. Write one, or improve the picker. |
| All reached | Some never reached | The SUT does something the rules do not describe, or guards against something that cannot happen. |
| All reached | All reached | Everything the SUT does was exercised. |

## What this does not show

* **Code that ran but that nothing checked.** A branch can run and leave a
  mark no observer sees. Coverage counts it as reached. Planting small changes
  in the SUT and seeing whether the run still passes would find those.
* **The Rust machine.** Not measured.
* **Which scenario reached what.** One total for the whole run. Keeping the
  random scenarios that reach new branches, and dropping the rest, needs a
  count for each scenario.

## What it would take to make this part of the tool

* A report of which outcomes of each rule the scenarios reached. Listed as
  "reporting what the scenarios cover", not built.
* A way to say which of the four kinds each leftover is, so that a new
  leftover stands out.
