"""Compare complete generated scripts, search witnesses and live probe paths."""
from pathlib import Path
import json
import os
import shutil
import subprocess
import sys

here = Path(__file__).resolve().parent
build = here.parent / ".lake/independent/search"
reference = here.parents[1] / ".lake/build/lib/lean"
lean = shutil.which("lean") or str(Path.home() / ".elan/bin/lean")

adapters = {
    "Reglur": """
  let possible := rulebook.everythingToReach
  let known := fun all => rulebook.reachedByScripts
    (if all then [] else rulebook.scripts.take rulebook.scenarios.length)
  let generate := fun (seed lo hi : Nat) =>
    let s := {rulebook with shortest := lo, longest := hi}.randomScript chooseStep seed
    (s.name, s.steps.map fun step => (step.actions,step.thorough))
  let probe := fun mode log places all =>
    rulebook.explore python #[driver, log, mode] 12 "trial" (some places) all
""",
    "Search": """
  let possible := rulebook.targets
  let known := fun all => (rulebook.covered all).toOption.get!
  let generate := fun (seed lo hi : Nat) =>
    let actions := rulebook.generate chooseStep rulebook.start seed lo hi
    (s!"random {seed}",actions.map fun a => ([a],true))
  let probe := fun mode log places all =>
    rulebook.explore python #[driver, log, mode] 12 "trial" places all
""",
}

main = """
  let bounds := [(0,0),(3,3),(4,1),(2,6),(5,35)]
  let generated := bounds.flatMap fun (lo,hi) =>
    (List.range 32).map fun seed => generate seed lo hi
  let mut result := Json.mkObj [("scripts",toJson generated),("targets",toJson possible)]
  for all in [false,true] do
    let hits := (known all).eraseDups.mergeSort
    let wanted := possible.filter (!hits.contains ·)
    result := result.setObjVal! s!"covered-{all}" (toJson hits)
    for (models,draws) in [(0,40),(1,0),(1,1),(2,2),(5,3),(100,1),(5000,40)] do
      let found := rulebook.search chooseStep wanted models draws
      result := result.setObjVal! s!"search-{all}-{models}-{draws}" (toJson found)
  for (mode,all) in [("probes",false),("everything",true),("silent",false),("fail",false),
      ("restart",false),("interrupted",false),("fixture",false),("fail-silent",false),
      ("single-failure",false)] do
    let code ← probe mode (base ++ mode ++ ".log") (base ++ mode ++ ".places") all
    result := result.setObjVal! mode (toJson code.toNat)
  IO.FS.writeFile (base ++ "results.json") result.compress
"""


def invoke(path, args):
    p = subprocess.run([lean, *args], cwd=here, env=dict(os.environ, LEAN_PATH=str(path)),
                       capture_output=True, text=True, encoding="utf-8", timeout=90)
    if p.returncode:
        raise SystemExit(p.stdout + p.stderr)
    return p.stdout + p.stderr


def run(name, source, module, path):
    base = build / f"{name}-{module}"
    base.mkdir(exist_ok=True)
    source = source.replace("import Reglur", "import " + module)
    source += f"""
open Lean {name}
def main (args : List String) : IO Unit := do
  let [python,driver,base] := args | throw (IO.userError "missing arguments")
""" + adapters[module] + main
    program = base / "Main.lean"
    program.write_text(source, encoding="utf-8")
    for suffix in ("*.log", "*.places"):
        for file in base.glob(suffix):
            file.unlink()
    output = invoke(path, ["--run", program, sys.executable, here / "probe_driver.py", str(base) + "/"])
    (base / "output.txt").write_text(output, encoding="utf-8")
    result = json.loads((base / "results.json").read_text())
    for mode in ("probes", "everything", "silent", "fail", "restart", "interrupted", "fixture",
                 "fail-silent", "single-failure"):
        places = base / f"{mode}.places"
        result[mode + "-places"] = places.read_text().splitlines() if places.exists() else None
        paths = []
        for line in (base / f"{mode}.log").read_text().splitlines():
            action = json.loads(line)
            if "scenario" in action:
                paths.append([action["scenario"], action["run"]])
            else:
                paths[-1].append(action)
        result[mode + "-paths"] = paths
    return result


if __name__ == "__main__":
    build.mkdir(parents=True, exist_ok=True)
    for module in ("Second", "Transport", "Search"):
        invoke(build, [here / (module + ".lean"), "-o", build / (module + ".olean")])
    failed = False
    for name in ("Signal", "Turnstile"):
        source = (here.parent / f"Fixtures/{name}.lean").read_text(encoding="utf-8")
        second = run(name, source, "Search", build)
        original = run(name, source, "Reglur", reference)
        for key, expected in original.items():
            actual = second[key]
            if actual != expected:
                failed = True
                if isinstance(actual, list) and isinstance(expected, list):
                    i = next((i for i, pair in enumerate(zip(actual, expected)) if pair[0] != pair[1]),
                             min(len(actual), len(expected)))
                    print(name, key, "first difference", i, str(actual[i:i+1])[:180],
                          "vs", str(expected[i:i+1])[:180])
                else:
                    print(name, key, actual, "vs", expected)
        print(name, len(second["scripts"]), "seed cases,", len(second["targets"]), "targets,",
              len(second["probes-paths"]), "probe scripts,", second["probes-places"])
    sys.exit(int(failed))
