"""Compare worker-local protocol order without imposing a global process order."""
import json
import re
import shutil
import sys

from publication import here, invoke, reference

build = here.parent / ".lake/independent/parallel"
# mode, jobs, selection, expected status
cases = [
    ("overlap", 3, "", 0),
    ("overlap", 2, "Walk", 0),
    ("overlap", 8, "Booked", 0),
    ("overlap", 0, "random", 0),
    ("overlap", 3, "missing", 2),
    ("fail", 3, "", 1),
    ("start-eof", 2, "", 2),
    ("cap", 2, "", 2),
    ("mixed", 2, "", 1),
    ("reset", 2, "", 2),
    ("reset-fail", 2, "", 1),
    ("malformed", 2, "", 2),
    ("scenario", 2, "", 0),
    ("expired", 2, "", 0),
    ("run", 2, "", 2),
    ("zero", 2, "", 2),
    ("stall", 2, "", 2),
    ("greeting", 2, "", 2),
    ("grace", 2, "", 2),
]
counter = [("overlap", 3, "", 0), ("overlap", 2, "Resume", 0), ("fail", 2, "", 1),
           ("start-eof", 2, "", 2)]


def traces(folder, mode, workers):
    streams = []
    prefixes = set()
    starts = set()
    budgets = {}
    for path in folder.glob("*.jsonl"):
        stream = []
        number = None
        for line in path.read_text().splitlines():
            at, msg = json.loads(line)
            if isinstance(msg, dict) and "hello" not in msg:
                body = next(iter(msg.values()))
                if "start" in msg:
                    token, suffix = body["run"].split("-")
                    number = int(suffix)
                    if not re.fullmatch("[a-z0-9]{6}", token) or suffix != f"{number:03}" or number in starts:
                        raise ValueError(msg)
                    prefixes.add(token)
                    starts.add(number)
                    body["run"] = "RUN-" + suffix
                    budgets[number] = []
                if "perform" in msg and "takeNumber" in body["action"]:
                    data = body["action"]["takeNumber"]
                    customer, run = data["customer"].split("-", 1)
                    if run != f"{token}-{number:03}":
                        raise ValueError(msg)
                    data["customer"] = customer
                within = body.pop("within")
                if mode in ("zero", "greeting") and within != 0:
                    raise ValueError(msg)
                if not 0 <= within <= (2000 if mode == "stall" else 5000):
                    raise ValueError(msg)
                budgets[number].append((at, within))
            stream.append(msg)
        streams.append(stream)
    if len(prefixes) > 1 or any((folder / f).exists() for f in ("missed", "leaked", "overdue")):
        raise ValueError(f"{folder}: isolation or rendezvous failed")
    if mode == "overlap" and len(streams) != workers:
        raise ValueError(f"{folder}: expected {workers} processes, got {len(streams)}")
    if mode == "zero" and not starts.issubset({1, 2}):
        raise ValueError(f"{folder}: an expired worker started another script")
    if mode in ("scenario", "expired", "run", "grace"):
        for i, times in budgets.items():
            start, initial = times[0]
            if not 0 < initial <= 1000:
                raise ValueError((folder, i, times))
            for at, budget in times[1:]:
                if abs(budget - max(0, initial - (at - start) * 1000)) > 150:
                    raise ValueError((folder, i, times))
    return sorted(streams, key=lambda s: json.dumps(s, sort_keys=True))


def summary(text):
    if "TOTALS " in text:
        return json.loads(text.split("TOTALS ")[1].splitlines()[0])
    match = re.search(r'(\d+) scenarios, (\d+) passed, (\d+) failed, (?:([0-9]+) cut short, )?'
                      r'(?:(\d+) not run, )?(\d+) steps carried out', text)
    if match:
        return dict(zip(("passed", "failed", "interrupted", "skipped", "steps"),
                        map(int, match.groups("0")[1:]), strict=True))


def run(module, name, tests):
    source = (here.parent / f"Fixtures/{name}.lean").read_text(encoding="utf-8")
    source = source.replace("import Reglur", "import " + module)
    folders = []
    jobs = []
    for i, (mode, count, only, _) in enumerate(tests):
        folder = build / f"{name}-{module}-{i}"
        if folder.exists():
            shutil.rmtree(folder)
        folder.mkdir()
        selected = {"": 10 if name == "Tickets" else 4, "Walk": 3, "Booked": 2,
                    "random": 5, "missing": 0, "Resume": 2}[only]
        peers = min(max(1, count), selected)
        folders.append((folder, peers))
        job = (mode, count, only, str(folder), str(peers))
        jobs.append("(" + ",".join(map(json.dumps, job)) + ")")
    if module == "Reglur":
        call = '''rulebook.main (["run","--jobs",toString count,"--step-seconds",toString step,
      "--scenario-seconds",toString scenario] ++ (if only.isEmpty then [] else ["--only",only]) ++
      (runLimit.toList.flatMap fun s => ["--run-seconds",toString s]) ++ [python,driver,mode,folder,peers])'''
    else:
        call = '''rulebook.runDriver python #[driver,mode,folder,peers]
      {step := step*1000, scenario := scenario*1000, run := runLimit.map (· * 1000)}
      (if only.isEmpty then none else some only) count
      (fun t => IO.println ("TOTALS " ++ (Lean.toJson t).compress))'''
    source += f"""
open {name}
def main (args : List String) : IO Unit := do
  let [python,driver] := args | throw (IO.userError "missing peer")
  let jobs : List (String × Nat × String × String × String) := [{','.join(jobs)}]
  for (mode,count,only,folder,peers) in jobs do
    IO.println "BEGIN CASE"
    let step := if mode == "stall" then 2 else 5
    let scenario := if ["scenario","expired","grace"].contains mode then 1 else 600
    let runLimit := if ["run","greeting"].contains mode then some 1 else if mode == "zero" then some 0 else none
    let code ← {call}
    IO.println s!"END CASE {{code}}"
"""
    program = build / f"{name}{module}Workers.lean"
    program.write_text(source, encoding="utf-8")
    output = invoke(reference if module == "Reglur" else build,
                    ["--run", program, sys.executable, here / "worker_driver.py"])
    program.with_suffix(".txt").write_text(output, encoding="utf-8")
    results = []
    for (folder, workers), case, part in zip(folders, tests, output.split("BEGIN CASE\n")[1:], strict=True):
        report, status = part.split("END CASE ")
        results.append((int(status), summary(report), traces(folder, case[0], workers)))
    return results


def compare(name, tests):
    actual = run("Transport", name, tests)
    expected = run("Reglur", name, tests)
    failed = False
    for case, left, right in zip(tests, actual, expected, strict=True):
        if case[0] == "zero":
            # A worker may reach admission in the same millisecond as the deadline.
            for status, totals, streams in (left, right):
                n = len(streams)
                if status != 2 or totals != dict(passed=n, failed=0, interrupted=0, skipped=10-n, steps=2*n):
                    raise ValueError((case, status, totals))
            print(name, "zero deadline: allowed starts", len(left[2]), len(right[2]))
            continue
        if left != right or case[-1] != right[0]:
            failed = True
            print(case, "second", left[:2], "reference", right[:2])
            if left[2] != right[2]:
                for group in (left[2], right[2]):
                    print([[m["start"]["run"] for m in stream if "start" in m] for stream in group])
        else:
            print(name, case, "matched", len(left[2]), "drivers", left[1])
    return failed


if __name__ == "__main__":
    build.mkdir(parents=True, exist_ok=True)
    for module in ("Second", "Transport"):
        invoke(build, [module + ".lean", "-o", build / (module + ".olean")])
    sys.exit(int(compare("Counter", counter) | compare("Tickets", cases)))
