"""Compile each branch separately, then combine only its exported Lean module."""
from concurrent.futures import ThreadPoolExecutor
from itertools import product
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from compare import compile_source, here, lean, paths, root
from import_reading import first_reading, owner, resolve


def build(directory, path, name, text):
    source = Path(directory) / "Toll" / (name + ".lean")
    source.parent.mkdir(exist_ok=True)
    source.write_text(text, encoding="utf8")
    p = subprocess.run([lean, "--root=" + directory, "-o", source.with_suffix(".olean"), source],
                       cwd=here, env=dict(os.environ, LEAN_PATH=path, LEAN_NUM_THREADS="2"),
                       capture_output=True, encoding="utf8", timeout=50)
    if p.returncode:
        raise ValueError((name, p.stdout + p.stderr))


def branches(src):
    yield "East", src["East"]
    yield "West", src["West"]
    for name, attr in {
        "Same": 'rule "Charge the posted price"',
        "Another": 'rule "Charge the agreed price"',
        "Change": 'transition "Prices stay the same"',
    }.items():
        yield name, f'import Toll.Base\nattribute [{attr}] Toll.Charges.charged\n'
    yield "Proof", 'import Toll.Base\nattribute [evidence "Free"] Toll.Charges.zero\n'
    yield "Example", 'import Toll.Base\nattribute [illustrates [Toll.Charges.paid]] Toll.Charges.crossing\n'
    yield "Detour", "import Toll.East\n"
    yield "Shared", """import Toll.Base
namespace Toll
structure Ticket where
  serial : Nat
def booth : Reglur.Observer Model Ticket where
  name := "booth"
  sees m := ⟨m.total⟩
def returnTrip : Scenario Unit := do pay 75
def Model.refund (m : Model) : Reglur.Outcome Model Nat String := ⟨0, [], m⟩
@[action] structure Inspect where
  ticket : Nat
end Toll"""
    for suffix in ["A", "B"]:
        for label, annotation in {
            "Domain": "entity serial" if suffix == "A" else "value",
            "Observe": "observer",
            "Trip": f'scenario "Trip {suffix}"',
            "Step": "action" if suffix == "A" else "fixture",
        }.items():
            subject = {"Domain": "Ticket", "Observe": "booth", "Trip": "returnTrip", "Step": "Model.refund"}[label]
            yield label + suffix, f"import Toll.Shared\nattribute [{annotation}] Toll.{subject}\n"
        yield "Handle" + suffix, f"""import Toll.Shared
@[handler] def Toll.inspect{suffix} (m : Toll.Model) (r : Toll.Inspect) :
    Reglur.Outcome Toll.Model Nat String := ⟨r.ticket, [], m⟩"""


def assemble(src, imports):
    header = "\n".join("import Toll." + name for name in imports)
    original = "import Toll.East\nimport Toll.West"
    return src["Book"].replace(original, header) + "\n#eval IO.println Toll.rulebook.catalog"


def cases(src):
    east, west = "East", "West"
    for label, names in [("separate", [east, west]), ("reverse", [west, east]),
                         ("diamond", ["Detour", west, east]), ("one branch", [west])]:
        yield label, assemble(src, names), None
    for name, role, target in [
        ("Same", "requirement", "charged"), ("Another", "requirement", "charged"),
        ("Change", "requirement", "charged"), ("Proof", "proof", "zero"),
        ("Example", "illustration", "crossing"),
    ]:
        for order in [[east, west, name], [name, west, east]]:
            yield "/".join(order), assemble(src, order), (role, "Toll.Charges." + target)
    for prefix, role, target in [("Domain", "domain", "Ticket"), ("Observe", "observer", "booth"),
                                 ("Trip", "scenario", "returnTrip"), ("Step", "step", "Model.refund"),
                                 ("Handle", "handler", "Inspect")]:
        names = [prefix + "A", prefix + "B"]
        text = assemble(src, names)
        if role in {"step", "handler"}:
            text = text.split('declare_rulebook')[0] + "declare_actions\nend Toll"
        yield prefix, text, (role, "Toll." + target)
    both = assemble(src, [east, west, "Proof", "Change"])
    yield "proof first", both, ("proof", "Toll.Charges.zero")
    yield "rule first", assemble(src, [east, west, "Change", "Proof"]), ("requirement", "Toll.Charges.charged")
    yield "keys first", both.replace('"Road tolls"', '"Road tolls" where\n  invalid := 0'), ("unknown", "invalid")
    yield "scope first", assemble(src, [east, west, "Example", "Change"]), ("requirement", "Toll.Charges.charged")
    for macro in ["rules_for%", "laws_for% view"]:
        text = """import Toll.East
import Toll.Change
def view : Reglur.Observer Nat Nat := ⟨"counter", false, id⟩
def selected := """ + macro + " [Toll.Charges.charged]"
        yield macro, text, ("requirement", "Toll.Charges.charged")
    yield "selected out of namespace", """import Toll.ObserveA
import Toll.ObserveB
namespace Edition
declare_rulebook "Remote tolls"
end Edition""", ("observer", "Toll.booth")
    yield "model before illustration links", """import Toll.West
import Toll.Example
namespace Edition
declare_rulebook "Remote tolls"
end Edition""", ("illustration", "Toll.Charges.crossing")
    yield "unrelated book", """import Toll.East
import Toll.Change
import Toll.West
import Toll.Proof
import Toll.Example
namespace Pass
structure Gate where
  openCount : Nat := 0
@[action] def Gate.close (m : Gate) : Reglur.Outcome Gate Nat String := ⟨0, [], m⟩
declare_actions
declare_rulebook "Pass"
end Pass
#eval IO.println Pass.rulebook.catalog""", None


def compare(src, path):
    books = {}
    with TemporaryDirectory() as d:
        search = os.pathsep.join([d, str(path)])
        build(d, search, "Base", src["Base"])
        for name, text in branches(src):
            build(d, search, name, text)
        for label, text, problem in cases(src):
            ok, out = compile_source(text, search)
            if ok != (problem is None) or "PANIC" in out:
                raise ValueError((label, path, out[:450]))
            if problem is not None:
                error = next((line for line in out.splitlines() if "error" in line), "")
                if not all(token in error for token in problem):
                    raise ValueError((label, path, error))
                marker = (problem[1] if "def selected :=" in text else
                          "invalid" if label == "keys first" else
                          "declare_actions" if problem[0] in {"handler", "step"} else "declare_rulebook")
                line, column = next((i, line.index(marker)) for i, line in enumerate(text.splitlines(), 1)
                                    if marker in line)
                if not error.startswith(f"<stdin>:{line}:{column}:"):
                    raise ValueError((label, path, error))
                books[label] = (line, column)
                continue
            catalog = json.loads(out.splitlines()[-1])
            books[label] = catalog
            if label == "unrelated book":
                assert [e["id"] for e in catalog] == ["Pass.Gate.close"]
                continue
            by_id = {e["id"]: e for e in catalog}
            assert len(by_id) == len(catalog)
            for name in ["paid", "zero", "crossing"] + ([] if label == "one branch" else ["charged"]):
                item = by_id["Toll.Charges." + name]
                assert item["chapter"] == owner(item["id"], ["Toll.East", "Toll.West", "Toll.Charges"])
            targets = first_reading["proof"]
            assert by_id["Toll.Charges.zero"]["targets"] == (targets[:1] if label == "one branch" else targets)
            assert by_id["Toll.Charges.crossing"]["targets"] == ["Toll.Charges.paid"]
        assert books["separate"] == books["reverse"] == books["diamond"]
    return books


def published():
    html = (root / "rulebook/reglur.html").read_text(encoding="utf8")
    catalog = json.loads(html.split('id="book">')[1].split("</script>")[0])["catalog"]
    [entry] = [e for e in catalog if e["id"] == "ReglurSpec.Composition.competing"]
    src = dict(re.findall(r"Toll/(\w+)\.lean\n\n```lean\n(.*?)\n```", entry["description"], re.S))
    if src != {p.stem: p.read_text(encoding="utf8").strip() for p in (here / "Toll").glob("*.lean")}:
        raise ValueError("republish Toll")
    return src


def check_rule():
    roles = ["requirement", "proof", "domain", "scenario", "illustration", "observer", "step", "handler"]
    def literal(key):
        return f"⟨.{key[0]}, `{key[1]}⟩"
    checks = []
    for left, right, order in product(roles, roles, [("East", "West"), ("West", "East")]):
        x, y = (left, "Toll.x"), (right, "Toll.y")
        modules = {"Base": [x, y], "East": [x], "West": [y]}
        dependencies = [["Base", name] for name in order]
        try:
            resolve(dependencies, modules, "Toll", ["Toll.x", "Toll.y"])
        except ValueError as conflict:
            expected = literal(conflict.args)
        else:
            raise AssertionError("missed conflict")
        entries = [x, y] + [modules[name][0] for name in order]
        checks.append(f"#guard decide (competing [{','.join(map(literal, entries))}] (some {expected}))")
    src = """import ReglurSpec.Chapters
open ReglurSpec.Composition
local instance (xs : List Annotation) (p : Option Annotation) : Decidable (competing xs p) := by
  unfold competing; infer_instance
#guard decide (competing [⟨.scenario, `Toll.trip⟩, ⟨.illustration, `Toll.trip⟩] none)
""" + "\n".join(checks)
    ok, out = compile_source(src, os.pathsep.join(map(str, [paths[0], root / "rulebook/.lake/build/lib/lean"])))
    if not ok:
        raise ValueError(out[:500])
    print(f"Published rule matched {len(checks)} competing assignment orders and one compatible role pair")


if __name__ == "__main__":
    check_rule()
    src = published()
    with ThreadPoolExecutor(2) as pool:
        a, b = pool.map(lambda path: compare(src, path), paths)
    if a != b:
        raise ValueError([label for label in a if a[label] != b[label]])
    accepted = sum(problem is None for _, _, problem in cases(src))
    print(f"Toll: both compilers matched {accepted} catalogs and {len(a)-accepted} first diagnostics")
