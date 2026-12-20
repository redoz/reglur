"""Run the same source through two compilers with isolated module paths."""
from pathlib import Path
import json
import os
import shutil
import subprocess
import sys

here = Path(__file__).resolve().parent
build = here.parent / ".lake/independent/transport"
reference = here.parents[1] / ".lake/build/lib/lean"
lean = shutil.which("lean") or str(Path.home() / ".elan/bin/lean")

# Only the adapter knows which compiler is running. Each runner launches
# its own driver and is responsible for every byte of the conversation.
cases = [
    ("reset", "normal", "", 4, 0),
    ("reverse", "normal", "Need first", 4, 0),
    ("ledger", "unknown", "Ledger", 4, 0),
    ("delayed", "unknown", "Read reveals", 4, 0),
    ("ambiguous", "unknown", "Need first", 4, 2),
    ("collision", "alias", "Ledger", 4, 1),
    ("renamed", "renamed", "One key", 4, 1),
    ("same name across kinds", "normal", "A tag", 4, 0),
    ("wrong greeting", "stale", "One key", 4, 2),
    ("duplicate views", "duplicate", "One key", 4, 2),
    ("short group", "short", "Ledger", 4, 2),
    ("bad announcements", "bad-notices", "Ledger", 4, 2),
    ("bad JSON", "garbage", "One key", 4, 2),
    ("late greeting", "late-hello", "One key", 2, 2),
    ("grace", "grace", "One key", 2, 0),
    ("scenario clock", "scenario", "One key", 4, 0),
    ("reconnect", "eof", "", 4, 2),
    ("interruption cap", "always-eof", "", 4, 2),
    ("deadline", "stall", "", 2, 2),
]


def invoke(path, args, timeout=60):
    subprocess.run([lean, *args], cwd=here, env=dict(os.environ, LEAN_PATH=str(path)),
                   check=True, timeout=timeout)


def run(module, path):
    source = (here.parent / "Fixtures/Lockers.lean").read_text(encoding="utf-8")
    source = source.replace("import Reglur", "import " + module)
    if module == "Reglur":
        call = '''Lockers.rulebook.main (["run","--step-seconds",toString seconds,
        "--scenario-seconds",toString scenarioSeconds] ++
        (if only.isEmpty then [] else ["--only",only]) ++ [python,driver,mode,log])'''
    else:
        call = '''Lockers.rulebook.runDriver python #[driver,mode,log]
        {step := seconds * 1000, scenario := scenarioSeconds * 1000}
        (if only.isEmpty then none else some only)'''
    jobs = [(mode, only, seconds, str(build / f"{module}-{i}.jsonl"))
            for i, (_, mode, only, seconds, _) in enumerate(cases)]
    for *_, log in jobs:
        Path(log).unlink(missing_ok=True)
        Path(log + ".overdue").unlink(missing_ok=True)
    inputs = "[" + ", ".join("(" + ", ".join(map(json.dumps, job)) + ")" for job in jobs) + "]"
    source += '''
def main (args : List String) : IO Unit := do
  let [python,driver,results] := args | throw (IO.userError "missing arguments")
  let jobs : List (String × String × Nat × String) := JOBS
  let mut codes := #[]
  for (mode,only,seconds,log) in jobs do
    let scenarioSeconds := if mode == "scenario" then 1 else 600
    let code ← CALL
    codes := codes.push code.toNat
  IO.FS.writeFile results (Lean.toJson codes).compress
'''.replace("JOBS", inputs).replace("CALL", call)
    program = build / f"Run{module}.lean"
    program.write_text(source, encoding="utf-8")
    results = build / f"{module}-codes.json"
    invoke(path, ["--run", program, sys.executable, here / "locker_driver.py", results])
    codes = json.loads(results.read_text())
    traces = []
    for code, (mode, _, seconds, log) in zip(codes, jobs, strict=True):
        if Path(log + ".overdue").exists():
            raise RuntimeError("stalled driver survived its deadline")
        trace = []
        prefix = None
        times = []
        starts = []
        budgets = []
        for line in Path(log).read_text().splitlines():
            at, msg = json.loads(line)
            times.append(at)
            if "start" in msg:
                run_id = msg["start"]["run"]
                if prefix is None:
                    prefix = run_id[:6]
                starts.append(int(run_id[7:]))
            if isinstance(msg, dict) and "hello" not in msg:
                body = next(iter(msg.values()))
                budgets.append(body.pop("within"))
                if not 0 <= budgets[-1] <= 1000 * seconds:
                    raise ValueError(f"{module} sent invalid budget: {line}")
            text = json.dumps(msg, sort_keys=True)
            trace.append(text.replace(prefix + "-", "RUN-") if prefix else text)
        if mode == "scenario" and not (len(budgets) == 4 and 0 < budgets[1] <= budgets[0] - 200 <= 800):
            raise ValueError(f"{module} did not debit start time: {budgets}")
        if mode in ("stall", "eof") and starts != [1, 2, 3, 4, 5, 6, 7]:
            raise ValueError(f"{module} skipped or retried a script: {starts}")
        if mode == "always-eof" and starts != [1, 2, 3]:
            raise ValueError(f"{module} did not stop after three interruptions: {starts}")
        if mode == "stall" and not 3.3 <= times[3] - times[2] < 6:
            raise ValueError(f"{module} replaced the driver after {times[3] - times[2]:.2f}s")
        traces.append((code, trace))
    return traces


if __name__ == "__main__":
    build.mkdir(parents=True, exist_ok=True)
    for name in ("Second", "Transport"):
        invoke(build, [here / (name + ".lean"), "-o", build / (name + ".olean")])
    second = run("Transport", build)
    original = run("Reglur", reference)
    mismatches = []
    for case, (a, left), (b, right) in zip(cases, second, original, strict=True):
        print(case[0], "expected", case[-1], "second", a, "reference", b,
              "messages", len(left), len(right))
        if a != case[-1] or b != a or left != right:
            mismatches.append(case[0])
    if mismatches:
        raise SystemExit(f"Transport differences: {mismatches}")
