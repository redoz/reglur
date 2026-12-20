"""Compare law verdicts and protocol traces on the same recorded scenarios."""
import json
import re
import sys

from publication import here, invoke, reference

build = here.parent / ".lake/independent/laws"
cases = [
    ("normal", "", 0),
    ("different", "", 0),
    ("first", "", 1),
    ("previous", "", 1),
    ("both", "", 1),
    ("both", "ten litres", 1),
    ("both", "Keep", 0),
    ("setup", "", 2),
    ("setup-view", "", 2),
    ("after-setup", "", 1),
    ("gap", "", 1),
    ("gap-limit", "", 1),
    ("group", "", 1),
    ("generated", "", 1),
    ("short", "", 2),
    ("duplicate", "", 2),
    ("bad-view", "", 2),
    ("interrupt", "", 2),
    ("mixed", "", 1),
    ("normal", "tank gauge", 0),
    ("normal", "Top up twice", 2),
]


def run(name, module, jobs):
    source = (here.parent / f"Fixtures/{name}.lean").read_text(encoding="utf-8")
    source = source.replace("import Reglur", "import " + module)
    if module == "Reglur":
        call = '''rulebook.main (["laws","--step-seconds","5"] ++
      (if only.isEmpty then [] else ["--only",only]) ++ [python,driver,mode,log])'''
    else:
        call = '''rulebook.checkDriver python #[driver,mode,log] 5000
      (if only.isEmpty then none else some only)'''
    inputs = []
    logs = []
    for i, (mode, only, _) in enumerate(jobs):
        log = build / f"{name}-{module}-{i}.jsonl"
        log.unlink(missing_ok=True)
        logs.append(log)
        inputs.append("(" + ",".join(map(json.dumps, [mode, only, str(log)])) + ")")
    source += f"""
open {name}
def main (args : List String) : IO Unit := do
  let [python,driver] := args | throw (IO.userError "missing peer")
  let jobs : List (String × String × String) := [{','.join(inputs)}]
  for (mode,only,log) in jobs do
    IO.println "BEGIN CASE"
    let status ← {call}
    IO.println s!"END CASE {{status}}"
"""
    program = build / f"{name}-{module}.lean"
    program.write_text(source, encoding="utf-8")
    text = invoke(reference if module == "Reglur" else build,
                  ["--run", program, sys.executable, here / "gauge_driver.py"])
    program.with_suffix(".txt").write_text(text, encoding="utf-8")
    results = []
    for log, part in zip(logs, text.split("BEGIN CASE\n")[1:], strict=True):
        report, status = part.split("END CASE ")
        trace = []
        token = None
        starts = 0
        for line in log.read_text().splitlines() if log.exists() else []:
            msg = json.loads(line)
            if isinstance(msg, dict) and "hello" not in msg:
                body = next(iter(msg.values()))
                if not 0 <= body.pop("within") <= 5000:
                    raise ValueError(msg)
                if "run" in body:
                    starts += 1
                    token = token or body["run"][:6]
                    if not re.fullmatch("[a-z0-9]{6}", token) or body["run"] != f"{token}-L{starts}":
                        raise ValueError(f"{module} sent an inconsistent law run identifier: {body}")
                    body["run"] = f"RUN-L{starts}"
            trace.append(msg)
        failures = re.findall(r"^BROKEN  (.*?)   \(run .*\)\n +step (\d+) of \d+.*\n +the law: (.*)$",
                              report, re.MULTILINE)
        cuts = re.findall(r"^CUT SHORT  (.*)$", report, re.MULTILINE)
        counts = re.findall(r"(\d+) steps carried out", report)
        if starts and (len(counts) != 1 or bool(failures) != (int(status) == 1)):
            raise ValueError(f"Unrecognised {module} law report: {report}")
        results.append((int(status), trace, failures, cuts, counts))
    return results


if __name__ == "__main__":
    build.mkdir(parents=True, exist_ok=True)
    for module in ("Second", "Transport"):
        invoke(build, [module + ".lean", "-o", build / (module + ".olean")])
    failed = False
    for name, jobs in [("Reservoir", cases), ("Garden", [("normal", "", 2), ("lost", "", 1)]),
                       ("Signal", [("normal", "", 2)])]:
        actual = run(name, "Transport", jobs)
        expected = run(name, "Reglur", jobs)
        for job, left, right in zip(jobs, actual, expected, strict=True):
            mode, only, code = job
            if left != right or right[0] != code:
                failed = True
                print(name, job, "expected", code, "second", left[0], left[2:], "reference", right[0], right[2:])
                if left[1] != right[1]:
                    i = next((i for i, (a, b) in enumerate(zip(left[1], right[1])) if a != b),
                             min(len(left[1]), len(right[1])))
                    print("message", i, left[1][i:i+1], "vs", right[1][i:i+1])
            else:
                print(name, mode, only, "matched", code, len(left[1]), "messages", *left[2])
    sys.exit(int(failed))
