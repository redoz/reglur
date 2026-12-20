"""Use the original search predictions with the revised, published source format."""
from concurrent.futures import ThreadPoolExecutor
from itertools import groupby
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from compare import compile_source, here, lean, reference
from hold_reading import budgets, call, perform, predict, search


paths = [reference, here.parent / "independent/.lake/build/lib/lean"]
cases = [(m, d, all_targets) for m, d in budgets for all_targets in (False, True)]
heading = "\nScenarios for what was found:\n"


def published():
    html = (here.parent / "reglur.html").read_text(encoding="utf8")
    catalog = json.loads(html.split('id="book">')[1].split("</script>")[0])["catalog"]
    sources = {}
    for rule in ("suggestedScenario", "signal", "retained"):
        [e] = [e for e in catalog if e["id"] == "ReglurSpec.Exploration." + rule]
        [src] = re.findall(r"```lean\n(.*?)\n```", e["description"], re.S)
        name = re.search(r"namespace (\w+)", src)[1]
        sources[name] = src
    assert sources["LibraryHold"] == (here / "LibraryHold.lean").read_text(encoding="utf8").strip()
    return sources


def groups(case):
    visits, found, missing = search(*case)
    paths = {}
    for label, actions in found.items():
        paths.setdefault(tuple(actions), []).append(label)
    return visits, paths, missing


def response(actions):
    model = None
    for action in actions:
        model, hits = perform(model, action)
    return "." + hits[0].split(": ")[1]


def suggestion(labels, actions):
    name = "reaches" + "".join(w[0].upper() + w[1:] for w in re.findall("[a-zA-Z0-9]+", labels[0]))
    title = json.dumps("reaches " + labels[0])
    lines = ["", "/-- Found by `reach`. It reaches:", "", *["* " + t for t in labels]]
    lines[-1] += " -/"
    lines += [f"@[scenario {title}]", f"def {name} : Scenario Unit := do"]
    for step, repetitions in groupby(map(call, actions[:-1])):
        n = len(list(repetitions))
        lines.append("  " + step if n == 1 else f"  times {n} ({step})")
    return lines + ["  let result ← " + call(actions[-1]), "  expect result = " + response(actions)]


def report(case):
    visits, paths, missing = groups(case)
    count = sum(map(len, paths.values()))
    lines = ['rulebook "Library hold": 13 things to reach',
             "  2 there from the start" if case[2] else "  3 reached by the written scenarios",
             f"  {count} more found by searching {visits} models", f"  {len(missing)} not found"]
    if missing:
        lines += ["", "Not found. Either the rules cannot do it, or the search did not go far enough:"]
        lines += ["  " + label for label in missing]
    if paths:
        lines += ["", "Scenarios for what was found:"]
        for actions, labels in paths.items():
            lines += suggestion(labels, actions)
    return "\n".join(lines) + "\n"


def run(path, name, source):
    main = f"\ndef main : IO Unit := do\n"
    for models, draws, everything in cases:
        args = ["reach", "--models", str(models), "--draws", str(draws)]
        if everything:
            args.append("--everything")
        main += f'  let status ← {name}.rulebook.main {json.dumps(args)}\n'
        main += '  unless status == 0 do throw (IO.userError "search failed")\n  IO.println "---"\n'
    with TemporaryDirectory() as tmp:
        file = Path(tmp) / "SearchBook.lean"
        file.write_text(source + main, encoding="utf8")
        p = subprocess.run([lean, "--run", file], cwd=here, env=dict(os.environ, LEAN_PATH=str(path)),
                           capture_output=True, encoding="utf8", timeout=90)
        assert not p.returncode and not p.stderr, (p.stdout + p.stderr)[:900]
        outputs = p.stdout.split("---\n")
        assert outputs.pop() == ""
        return dict(zip(cases, outputs, strict=True))


def wire(action):
    if len(action) == 1:
        return action[0]
    return {action[0]: dict(zip(["patron", "pin"], action[1:]))}


def pasted(path, source, output, case):
    _, paths, _ = groups(case)
    blocks = output.split(heading)[1]
    src = source.replace("declare_rulebook", blocks + "\ndeclare_rulebook")
    src += """
#eval IO.println (Lean.toJson (LibraryHold.rulebook.scripts.drop 1 |>.map fun s =>
  (s.name, s.steps.map fun step => step.actions.map Lean.toJson))).compress
"""
    scripts = compile_source(path, src)
    assert scripts == [["reaches " + labels[0], [[wire(a)] for a in actions]]
                       for actions, labels in paths.items()], scripts
    # A pasted assertion must fail if the third incorrect attempt stops locking.
    changed = src.replace("⟨.locked, [.watch]", "⟨.retry, [.watch]")
    compile_source(path, changed, reject=True)
    return len(scripts)


def decisions(path):
    if path == reference:
        path = os.pathsep.join(map(str, [reference, here.parent / ".lake/build/lib/lean"]))
    src = """import ReglurSpec.Search
open ReglurSpec.Exploration
def reports := rules_for% [searchReport]
def grouped := rules_for% [suggestionGroups]
def calls := rules_for% [suggestedCall]
def blocks := rules_for% [suggestedScenario]
#guard calls.permits ⟨"expire", []⟩ "expire"
#guard calls.permits ⟨"move", [("by", "-3")]⟩ "move (-3)"
#guard calls.permits ⟨"read", [("slot", "some 1")]⟩ "read (some 1)"
#guard calls.permits ⟨"collect", [("patron", "p"), ("pin", "1000")]⟩ "collect (patron := p) (pin := 1000)"
#guard grouped.permits [("a",1),("b",2),("c",1)] [(1,["a","c"]),(2,["b"])]
#guard !grouped.permits [("a",1),("c",1)] [(1,["a"]),(1,["c"])]
"""
    def literal(value):
        return json.dumps(value, ensure_ascii=False)
    for case in cases:
        visits, paths, missing = groups(case)
        n = sum(map(len, paths.values()))
        entries = ",".join(f"({literal(t)},none)" for t in missing)
        lines = report(case).splitlines()
        if paths:
            lines = lines[:lines.index("Scenarios for what was found:") + 1]
        src += f'#guard reports.permits ⟨"Library hold",13,{literal(case[2])},{visits},{n},[{entries}]⟩ {literal(lines)}\n'
    for actions, labels in groups((8, 9, True))[1].items():
        inputs = f'⟨{literal(labels)},{literal(list(map(call, actions)))},{literal(response(actions))}⟩'
        src += f"#guard blocks.permits {inputs} {literal(suggestion(labels, actions))}\n"
    return compile_source(path, src + f"#eval {src.count('#guard')}\n")


if __name__ == "__main__":
    sources = published()
    with ThreadPoolExecutor(2) as pool:
        for name, source in sources.items():
            a, b = pool.map(lambda path: run(path, name, source), paths)
            for case in cases:
                assert a[case] == b[case], (name, case, a[case][:800], b[case][:800])
            if name == "LibraryHold":
                for case in cases:
                    assert a[case] == report(case), (case, a[case], report(case))
                full = (8, 9, True)
                assert predict(*full).count("@[scenario") == 11
                counts = list(pool.map(lambda p: pasted(p, source, a[full], full), paths))
                print(f"LibraryHold: {counts} pasted scenarios; both rejected the altered lockout")
            print(f"{name}: {len(cases)} complete search reports matched")
        print("Executable decisions:", list(pool.map(decisions, paths)))
