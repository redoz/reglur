"""Fresh action-block declarations compiled on isolated import paths."""
from concurrent.futures import ThreadPoolExecutor
from itertools import product
from pathlib import Path
import json
import os
import re
import subprocess
from tempfile import TemporaryDirectory
from block_reading import first_reading, inputs, pack
from compare import here, lean, reference


def build(directory):
    output = Path(directory) / "Reglur/Syntax.olean"
    output.parent.mkdir()
    subprocess.run([lean, "Reglur/Syntax.lean", "-o", output], cwd=here,
                   env=dict(os.environ, LEAN_PATH=directory), check=True)


def run(path, src):
    p = subprocess.run([lean, "--stdin"], input=src, cwd=here, encoding="utf8",
                       env=dict(os.environ, LEAN_PATH=str(path), LEAN_NUM_THREADS="2"),
                       capture_output=True, timeout=40)
    if "PANIC" in p.stdout + p.stderr:
        raise ValueError(p.stdout + p.stderr)
    return p.returncode == 0, p.stdout + p.stderr


def variants(source):
    yield "grouped", source
    s = source.replace("(small large : Nat)", "(small : Nat) (large : Nat)")
    yield "separate", s
    yield "nested", s.replace("some (rows, columns)", "some (rows, 2)").replace("rows * columns", "rows * 2")
    yield "pair", s.replace("let count :=", "let (a, b) := (small, large)\n    let count :=").replace(
        "small + large", "a + b")
    yield "fallback reply", s.replace("refuse .missing belt.attempts", "hand back .packed belt.packed")
    yield "fallback steps", s.replace("else refuse", "else\n      announce .added 0\n      refuse")
    yield "bare match", s.replace(" else refuse .missing belt.attempts", "")
    yield "wrong receiver", s.replace("belt.packed :=", "other.packed :=")
    for key, name in [("model", "belt"), ("entry", "before")]:
        yield key + " input", s.replace("small", name)
        yield key + " local", s.replace("let count :=", f"let {name} := belt\n    let count :=")
    yield "duplicate", s.replace("large", "small")
    yield "input shadows constant", s.replace("small", "minimum")
    yield "local shadows constant", s.replace("count := small", "minimum := small").replace(
        "belt.packed + count", "belt.packed + minimum")
    yield "model called before", source.replace("belt", "before")
    yield "group duplicate", source.replace("large", "small")
    yield "nested reserved", source.replace("rows", "before")
    yield "conditional fallback", source.replace("else refuse .missing belt.attempts",
                                                  "else refuse .missing belt.attempts if small = 0")
    yield "conditional reply", source.replace("else refuse .missing belt.attempts",
                                               "else hand back .packed belt.packed if small = 0")
    yield "fallback notices", source.replace("else refuse .missing belt.attempts",
        "else hand back .packed belt.packed").replace("  action pack",
        "  whenever belt.packed = before.packed, announce .added 0\n  action pack")
    yield "assignment fallback", source.replace("else refuse .missing belt.attempts", "else belt.packed := 0")
    yield "fallback binding", source.replace(".missing belt.attempts", ".missing rows")
    yield "missing ending", source.replace("hand back .packed belt.packed", "announce .added 1")
    yield "unreachable", source.replace("let count :=", "hand back .packed 0\n    let count :=")
    yield "input in hook", source.replace("≥ minimum", "≥ small")
    yield "local in hook", source.replace("≥ minimum", "≥ count")
    yield "whole model", source.replace("belt.packed := belt.packed + count",
                                        "belt := { belt with packed := belt.packed + count }")
    yield "nested field", source.replace("structure Model where", "structure Totals where").replace(
        "  attempts : Nat", "deriving DecidableEq\n\nstructure Model where\n  totals : Totals\n  attempts : Nat"
    ).replace("belt.packed", "belt.totals.packed").replace("before.packed", "before.totals.packed")
    yield "unqualified", source.replace(".inspected", "inspected").replace(
        ".missing", "missing").replace("back .packed", "back packed").replace(".added", "added")
    yield "several notices", source.replace(", announce .added (belt.packed - before.packed)",
        ",\n    announce .added (belt.packed - before.packed)\n    announce .added 0 if before.packed = 0")
    yield "ordinary lambda", source.replace("small + large", "(fun before => before + large) small")
    for token in ["pack", "step", "announcedSoFar", "blockNotices", "onSuccess", "complete", "«if»"]:
        yield "input " + token, source.replace("small", token)


adapter = """
open Sorting Lean
def outcome (o : Reglur.Outcome Model Reply Notice) : Json :=
  let (total, missing) : Option Nat × Option Nat := match o.returned with
    | .packed n => (some n, none)
    | .refused (.missing n) => (none, some n)
  let notes := o.announced.map fun
    | .inspected n => ("inspected", n)
    | .added n => ("added", n)
  toJson [toJson total, toJson missing, toJson notes, toJson o.model.packed, toJson o.model.attempts]
def labels : List (Option (Nat × Nat)) := [none, some (0,0), some (2,1), some (1,2), some (3,2)]
#eval IO.println (toJson ([0,7].flatMap fun p => [0,3].flatMap fun t =>
  [0,1,2].flatMap fun a => [0,1,4].flatMap fun b => labels.map fun l =>
    let m : Model := ⟨p,t⟩
    let direct := outcome (Sorting.pack m (large := b) (label := l) (KEY := a))
    let dispatched := outcome (perform m (.pack (label := l) (KEY := a) (large := b)))
    [direct, dispatched])).compress
"""

errors = {
    "fallback steps": "hand back", "conditional fallback": "hand back", "assignment fallback": "hand back",
    "conditional reply": "hand back",
    "bare match": "missing cases", "wrong receiver": "model|changed", "duplicate": "repeated",
    "model called before": "entry model", "group duplicate": "repeated", "nested reserved": "reserved",
    "fallback binding": "unknown identifier", "missing ending": "end|final", "unreachable": "follow|unreachable",
    "input in hook": "unknown identifier", "local in hook": "unknown identifier",
    **{f"{key} {role}": "reserved" for key in ["entry", "model"] for role in ["input", "local"]},
}


def expected(name):
    labels = [None, (0, 0), (2, 1), (1, 2), (3, 2)]
    for p, t, a, b, label in product((0, 7), (0, 3), range(3), (0, 1, 4), labels):
        result = pack(p, t, a, b, label, nested=name == "nested", keep=name.startswith("fallback "),
                      extra=name == "several notices")
        if name == "fallback notices" and result[3] == p:
            result[2].append(["added", 0])
        yield result


def check(case, paths):
    name, src = case
    key = re.search(r"action pack \((\S+)", src)[1]
    predicted = name not in errors
    if name in first_reading and name != "fallback reply":
        assert predicted == first_reading[name]
    if predicted:
        harness = adapter.replace("KEY", key)
        if name == "nested field":
            harness = harness.replace("⟨p,t⟩", "⟨⟨p⟩,t⟩").replace("o.model.packed", "o.model.totals.packed")
        src += harness
    positions = []
    for path in paths:
        ok, out = run(path, src)
        if ok != predicted:
            raise ValueError((name, path, out[:450]))
        if ok:
            pairs = json.loads(out.splitlines()[-1])
            for i, (pair, result) in enumerate(zip(pairs, expected(name), strict=True)):
                if pair != [result, result]:
                    raise ValueError((name, path, i, pair, result))
        else:
            error = next((l for l in out.splitlines() if "error" in l), "")
            if not re.search(errors[name], error, re.I):
                raise ValueError((name, path, error))
            positions.append(error.split(":")[1:3])
    if positions and positions[0] != positions[1]:
        raise ValueError((name, positions))
    return predicted


def published():
    html = (here.parent / "reglur.html").read_text(encoding="utf-8")
    book = json.loads(html.split('id="book">')[1].split("</script>")[0])
    [entry] = [e for e in book["catalog"] if e["id"] == "ReglurSpec.Behaviour.blockInputs"]
    [source] = re.findall(r"```lean\n(.*?)\n```", entry["description"], re.S)
    if source != (here / "Sorting.lean").read_text(encoding="utf8").strip():
        raise ValueError("republish Sorting")
    return source


def decisions():
    cases = []
    for model in ["belt", "before"]:
        for groups in [[], [["small", "large"], ["label"]], [["small"], ["large", "small"]],
                       [["before"]], [["belt"]], [["pack", "step"]]]:
            try:
                flat = inputs([(names, "Nat") for names in groups], model)
                answer = "some " + json.dumps([key for key, _ in flat])
            except ValueError:
                answer = "none"
            cases.append(f'#guard decide (blockInputs ⟨"{model}", {json.dumps(groups)}⟩ ({answer}))')
    for exhaustive in [False, True]:
        for ending in ["none", "some .refuse", "some .handBack", "some .other"]:
            valid = exhaustive if ending == "none" else ending != "some .other"
            cases.append(f"#guard decide (patternEnding ({json.dumps(exhaustive)}, {ending}) {json.dumps(valid)})")
    src = """import ReglurSpec.Language
open ReglurSpec.Behaviour
local instance (n : BlockNames) (r : Option (List String)) : Decidable (blockInputs n r) := by
  unfold blockInputs; infer_instance
local instance (p : Bool × Option OnMismatch) (r : Bool) : Decidable (patternEnding p r) := by
  unfold patternEnding; infer_instance
""" + "\n".join(cases)
    ok, out = run(os.pathsep.join(map(str, [reference, here.parent / ".lake/build/lib/lean"])), src)
    if not ok:
        raise ValueError(out[:450])
    print(f"Published block rules matched {len(cases)} name and pattern decisions")


if __name__ == "__main__":
    decisions()
    with TemporaryDirectory() as candidate, ThreadPoolExecutor(4) as pool:
        build(candidate)
        paths = [reference, candidate]
        results = list(pool.map(lambda c: check(c, paths), variants(published())))
        print(f"Sorting: {sum(results)} accepted blocks, {sum(results)*180} direct and dispatched outcomes,"
              f" {results.count(False)} rejections by reason and source position")
