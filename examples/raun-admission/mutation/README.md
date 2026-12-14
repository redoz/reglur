# Mutation testing Raun's admission logic against the rulebook

This asks one question: if the admission code in Raun were wrong in some small way, would the
rulebook notice?

[Stryker.NET](https://stryker-mutator.io/docs/stryker-net/introduction/) makes small changes
("mutants") to `ContentionGate.cs` and to `RunLoop.LaunchAsync`, one at a time, and runs a test
against each. Here the only test is the rulebook check: `admission.exe` run against the driver.
A mutant that the check catches is *killed*. One that it does not catch *survived*.

## How to run it

```powershell
.\run.ps1          # the full check: the model compares every answer (admission.exe run)
.\run.ps1 -Laws    # the laws alone, no model (admission.exe laws)
```

It needs the .NET SDK that Raun asks for, and Raun checked out beside this repository
(`-RaunRoot` says where, if it is somewhere else). The script prints the totals by status and
every survivor: file, line, the code as it was and as the mutant has it.

The full check takes about two minutes. The laws take about five: see "Things to know" below.

Nothing is written to Raun's folder at all, and nothing here except `bin` and `obj`. Stryker's
reports, the copy of Raun and a trace go to `%TEMP%\reglur-stryker` (`-Scratch` to change it).

## What a survivor means

One of three things. Reading the code around it tells which.

* **The mutant cannot behave differently.** For example `while (pending.Count > 0 || ...)` made
  `>= 0`, in a loop that also leaves through a `break`. Nothing could catch it.
* **The rulebook does not describe that code, or the driver cannot reach it.** The text of an
  exception message, a guard against `null`, a limit of 0.
* **The rulebook says it describes that behaviour, and no scenario notices the change.** That is
  a gap: a scenario is missing, or the rules are silent or wrong.

## How it works

The test project `Admission.Mutation` has one test. It starts `admission.exe` against the
`Admission.Driver.exe` in its own output folder and requires exit code 0.

* **The driver loads the mutated Raun.** The test project references Raun and the driver, so the
  driver and `Raun.dll` are both in its output folder. Stryker puts the mutated `Raun.dll` there.
* **The driver is told which mutant is on.** Stryker compiles all mutants into one assembly and
  switches one on in the test host, by setting the field `MutantControl.ActiveMutant` there. The
  loop runs in another process, so the test reads that field and passes the number on: it sets
  `STRYKER_MUTANT_ID_CONTROL_VAR` to the name of a variable and that variable to the number,
  which is how Stryker's own code in the driver's `Raun.dll` finds out.
* **Coverage analysis is off.** Stryker cannot see which mutants a child process reaches, and
  would skip them all as "not covered".
* **A loop that hangs fails the test.** The check is given 5 seconds for a step, and the test
  stops the whole process tree after 60 seconds. Stryker's own time limit is set above that, so
  a hang shows as *killed*, not as *timeout*.

### The proof that it works

Every check adds a line to the trace (`run-trace.txt` or `laws-trace.txt`): the mutant, how
`admission.exe` ended, and its last line of output. And every driver process adds a line as it
ends: the `Raun.dll` it had loaded and the value of `MutantControl.ActiveMutant` in it. The
driver is not changed for this: the test assembly is given to it as a .NET startup hook
(`StartupHook.cs`).

The script reads the trace and warns if a survivor was never reported by a driver, or if a
driver had another mutant on than the test told it. It also says how the killed ones were
killed: by a failing scenario (exit 1), or by a scenario that could not be finished (exit 2).

## Things to know

* **Raun is mutated in a copy, with one line changed.** Stryker gives up on a whole method when
  one of its mutants does not compile and it cannot tell which. `LaunchAsync` has one: without
  the `continue;` at the end of its `catch`, the local `refusedBy` is unassigned. So the script
  copies Raun's `src` to the scratch folder and writes `Type? refusedBy = null;` there. Line
  numbers stay the same. If that line is ever written differently the script warns, and then
  says so if every mutant in `LaunchAsync` came back as a compile error.
* **Some mutants are never tested.** Stryker changes `.Count` to `.Sum`, which does not compile
  on a property, and when it removes that mutant it removes others in the same expression with
  it (`pending.Count < 0`, `running.Count != 0` and so on). It also leaves out "remove this
  block" when it has other mutants inside the block. They show as *CompileError* and *Ignored*.
  Turning mutators off in the configuration does not help: an ignored mutant is still compiled.
* **Stryker's spans count characters, not lines.** `RunLoop.cs{16081..23154}`, not
  `{289..438}`. The script works out where `LaunchAsync` is each time.
* **`admission.exe laws DRIVER` does not end when the driver has ended.** A mutant that makes the
  driver throw is over in a second with `run` (exit 2) and takes the full 60 seconds with `laws`,
  until the test stops it. That is why the laws take longer, and why many of their kills are
  "did not end" and not a broken law.
* **After a run, the `Raun.dll` in `Admission.Mutation\bin` is the mutated one**, with no mutant
  on. It behaves as Raun does. Build again to replace it.
* The first lines of Stryker's log report compile errors in other files of Raun
  (`ScenarioCatalog.cs` and others). Stryker mutates the whole project and then keeps only the
  mutants asked for. They do not matter here.
