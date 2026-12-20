"""Reproduce Shoal scripts and generator state transitions from the published rules."""
import json
import os
import re
import subprocess

from compare import here, lean, reference
from shoal_reading import draw, examples


paths = [reference, here.parent / "independent/.lake/build/lib/lean"]
seeds = [*range(24), 2**64 - 1, 2**100 + 7]
weights = [[], [0], [0, 0, 0], [1], [0, 1, 0], [1, 0, 3], [2, 5, 0, 6], [2**40, 1]]
percentages = [0, 1, 50, 99, 100, 101]


def published():
    html = (here.parent / "reglur.html").read_text(encoding="utf8")
    catalog = json.loads(html.split('id="book">')[1].split("</script>")[0])["catalog"]
    [entry] = [e for e in catalog if e["id"] == "ReglurSpec.Exploration.emptyChoice"]
    [source] = re.findall(r"```lean\n(.*?)\n```", entry["description"], re.S)
    assert source == (here / "Shoal.lean").read_text(encoding="utf8").strip()
    return source


def seeded(seed):
    return ((seed + 1) * 11400714819323198485) % 2**64


def select(state, choices):
    roll, state = draw(state, sum(choices))
    for i, weight in enumerate(choices):
        if roll < weight:
            return i, state
        roll -= weight
    return None, state


def script(seed, count):
    _, state = draw(seeded(seed), 1)
    steps = []
    for i in range(count):
        _, state = draw(state, int(i > 0))
        _, state = draw(state, 0)
        offset, state = draw(state, 97)
        steps.append([[{"sample": {"depth": (3 if i else 12) + offset}}], True])
    return [f"random {seed}", steps]


def execute(path, source, invalid=False):
    result = subprocess.run([lean, "--stdin"], input=source, cwd=here, encoding="utf8",
                            env=dict(os.environ, LEAN_PATH=str(path)), capture_output=True, timeout=90)
    log = result.stdout + result.stderr
    assert "PANIC" not in log and result.returncode == int(invalid), log[:1300]
    return log


def check_scripts(path, source):
    program = source + """
open Lean Shoal
def scriptsAt (n : Nat) :=
  let book := {rulebook with shortest := n, longest := n, randomScenarios := 26}
  book.scripts.map fun s => (s.name, s.steps.map fun step => (step.actions, step.thorough))
#eval IO.println (toJson ([0,1,2,7].map scriptsAt)).compress
"""
    scripts = json.loads(execute(path, program).splitlines()[-1])
    for count, group in zip([0, 1, 2, 7], scripts, strict=True):
        assert group == [script(seed, count) for seed in range(26)], (count, group[:2])
    return sum(map(len, scripts))


def check_choices(path, source):
    program = source + """
open Lean Reglur Shoal
def results (seed : Nat) :=
  let r := Rng.seeded (seed := seed)
  let sample := fun (gen : Gen Nat) =>
    let (value, next) := StateT.run gen r
    (value, next.state)
  let pick := fun (ws : List Nat) => sample do
    let branches : List (Nat × Gen Depth) := ws.zipIdx.map fun (w,i) => (w, do
      let n ← Gen.below (n := 13)
      pure (Depth.mk (100 * (i+1) + n)))
    let depth ← Gen.weighted (choices := branches)
    return depth.metres
  let nested : Gen Nat := do
    let value ← Gen.weighted [(0, pure (Depth.mk 40)),
      (1, Gen.oneOf (choices := ([] : List Depth)))]
    return value.metres
  let zero := r.below (n := 0)
  [toJson (zero.1, zero.2.state), toJson (Gen.run (gen := Gen.below 0) (seed := seed)),
   toJson (sample nested), toJson ((WEIGHTS : List (List Nat)).map pick),
   toJson ((PERCENTAGES : List Nat).map fun p =>
     let (value, next) := StateT.run (Gen.chance (percent := p)) r
     (value, next.state)),
   toJson (([PICKERS] : List (Gen Nat)).map sample)]
#eval IO.println (toJson ((SEEDS : List Nat).map results)).compress
"""
    program = program.replace("WEIGHTS", str(weights)).replace("PERCENTAGES", str(percentages))
    program = program.replace("PICKERS", ",".join(expr for _, expr, _ in examples())).replace("SEEDS", str(seeds))
    rows = json.loads(execute(path, program).splitlines()[-1])
    for seed, row in zip(seeds, rows, strict=True):
        state = seeded(seed)
        high, after = draw(state, 0)
        offset, final = draw(after, 13)
        expected = []
        for ws in weights:
            index, _ = select(state, ws)
            expected.append([12, after] if index is None else [100*(index+1)+offset, final])
        chances = [[high % 100 < p, after] for p in percentages]
        first = [[n, after] for n in [high, 0, 0, 0, 9, 5]]
        assert row == [[high, after], high, [12, final], expected, chances, first], (seed, row)
    return len(rows) * (3 + len(weights) + len(percentages) + len(first))


def check_instances(path):
    source = """import Reglur
open Reglur
structure Reading where
  level : Nat
def dry : Gen Reading := Gen.oneOf []
def wet : Gen Reading := Gen.oneOf [⟨1⟩]
def absent : Gen Reading := Gen.weighted []
def certain : Gen Reading := Gen.weighted [(1, pure ⟨1⟩)]
"""
    log = execute(path, source, invalid=True)
    assert log.count("Inhabited Reading") == 4, log
    return re.findall(r"<stdin>:(\d+:\d+): error", log)


def decisions(path):
    checks = []
    for seed in seeds:
        state = seeded(seed)
        high, after = draw(state, 0)
        checks.append(f"#guard draws.permits ⟨{state},0⟩ ({high},{after})")
        for fallback in [0, 12, 57]:
            checks.append(f"#guard empty.permits ⟨{state},{fallback}⟩ ({fallback},{after})")
            checks.append(f"#guard !empty.permits ⟨{state},{fallback}⟩ ({fallback},{state})")
        for ws in weights:
            index, next_state = select(state, ws)
            winner = "none" if index is None else f"some {index}"
            checks.append(f"#guard choose.permits ⟨{state},{ws}⟩ ({winner},{next_state})")
        for percent in percentages:
            success = json.dumps(high % 100 < percent)
            checks.append(f"#guard odds.permits ⟨{state},{percent}⟩ ({success},{after})")
    search = os.pathsep.join(map(str, [reference, here.parent / ".lake/build/lib/lean"])) if path == reference else path
    execute(search, """import ReglurSpec.Search
open ReglurSpec.Exploration
def draws := rules_for% [draw]
def empty := rules_for% [emptyChoice]
def choose := rules_for% [selectedPosition]
def odds := rules_for% [chance]
""" + "\n".join(checks))
    return len(checks)


if __name__ == "__main__":
    source = published()
    failures = []
    for path in paths:
        samples = check_choices(path, source)
        scripts = check_scripts(path, source)
        failures.append(check_instances(path))
        checked = decisions(path)
    assert failures[0] == failures[1] and len(failures[0]) == 4, failures
    print(f"Shoal: both implementations matched {samples} generator results, {scripts} scripts, "
          f"four missing-instance errors and {checked} executable decisions without panics")
