"""Use the published Beacon source on isolated compiler paths."""
from concurrent.futures import ThreadPoolExecutor
from itertools import product
import json
import os
import re
from compare import book, here, reference, compile_source, diagnostics, published
from helper_reading import first_reading, record

paths = [reference, book / "independent/.lake/build/lib/lean"]


def variants(s):
    yield "sample", s
    head = s.split('@[scenario')[0]
    for label, body in {
        "times value": "times 2 sample",
        "together value": "let n ← together do\n    inspect\n    inspect\n    pure 5\n  expect n = 5",
        "inside read": "inspect\n  together do\n    light .green\n    expect (← returned) = .red\n    inspect",
        "inside expect": "together do\n    inspect\n    expect True\n    inspect",
        "inside result": "together do\n    let c ← inspect\n    light c",
        "fixture": "together do\n    reset\n    inspect",
        "singleton": "together do\n    inspect",
        "nested": "together do\n    race\n    inspect",
        "empty": "together do\n    pure ()",
        "last response": "race\n  expect (← returned) = .red",
        "last notices": "race\n  expect (← announced) = []",
        "one order fails": "race\n  expect (← see panel).lamp = .red",
        "different scripts": "race\n  light (← see panel).lamp",
        "literal left": "inspect\n  expect .red = (← returned)",
        "boolean": "inspect\n  expect (← returned) == .red",
    }.items():
        yield label, head + f'@[scenario "{label}"]\ndef trial : Scenario Unit := do\n  {body}\nend Beacon'


def extra_cases(s):
    head = s.split('@[scenario')[0]
    for label, valid, body in [
        ("named", True, """let c ← quickly (steps := sample)
  expectEqual (expected := .red) (actual := c)
  times (steps := sample) (count := 0)
  expectThat (condition := c = .red)
  verify (verdict := none)
  expect (← see (observer := panel)).lamp = c"""),
        ("entry notices", True, """light .green
  together do
    light .red
    expect (← announced) = [.green]
    inspect"""),
        ("discard", True, "together (steps := times 2 (inspect : Scenario Unit))"),
        ("implicit response", False, "together (times 2 inspect)"),
        ("fixture first", False, "together do\n    let _ ← reset\n    inspect"),
        ("entry failure", False, "inspect\n  together do\n    inspect\n    expect False"),
        ("two orders", False, "race\n  race\n  expect False"),
        ("unchanged", False, 'together (times 3 (inspect : Scenario Unit))\n  fail "offline"'),
        ("explicit", False, "race\n  expectEqual (← see panel).lamp .red"),
        ("default", False, "expectThat False"),
        ("custom", False, 'race\n  expectThat False (otherwise := "not ready")'),
        ("verdict", False, 'inspect\n  verify (some "not visible")'),
        ("second branch", False, "race\n  expect (← see panel).lamp = .green"),
        ("mode", False, "race\n  if (← see panel).lamp = .red then quickly inspect else inspect"),
        ("later assertion", False, "race\n  light (← see panel).lamp\n  expect (← returned) = .green"),
        ("parentheses", False, "inspect\n  expect ((← returned) = .green)"),
        ("left diagnostic", False, "inspect\n  expect .green = (← returned)"),
    ]:
        yield label, head + f'@[scenario "{label}"]\ndef trial : Scenario Unit := do\n  {body}\nend Beacon', valid
    for value, op in product(["true", "false"], ["=", "==", "helper"]):
        label = f"custom {value} {op}"
        expr = "expectEqual c .green" if op == "helper" else f"expect c {op} .green"
        yield label, head + f"""local instance : BEq Colour := ⟨fun _ _ => {value}⟩
@[scenario "{label}"]
def trial : Scenario Unit := do
  let c ← inspect
  {expr}
end Beacon""", op != "=" and value == "true"
    yield "only BEq model", s.replace("deriving DecidableEq", "deriving BEq"), True
    changing = head.replace("declare_actions", """@[action] def Model.toggle (m : Model) :
    Reglur.Outcome Model Colour Colour :=
  m.light (if m.lamp = .red then .green else .red)
declare_actions""")
    for size in (11, 12):
        label = f"{size} toggles"
        yield label, changing + f"""@[scenario "{label}"]
def trial : Scenario Unit := together (times {size} (toggle : Scenario Unit))
end Beacon""", 2**size <= 3000


def compare(case):
    name, src, valid = case
    if valid:
        if "declare_rulebook" not in src:
            src = src.replace("end Beacon", 'declare_rulebook "Beacon"\nend Beacon')
        src += """
#eval IO.println (Lean.toJson (Beacon.rulebook.scripts.map fun script =>
  (script.name, script.steps.map fun step => (step.actions.map Lean.toJson,step.thorough)))).compress
"""
        def result(path):
            [scripts] = [json.loads(m["data"]) for m in compile_source(path, src, 0)
                         if m["severity"] == "information"]
            return scripts
        a, b = map(result, paths)
        assert a == b and a, (name, a, b)
        if name == "sample":
            assert [[step[1] for step in steps] for _, steps in a] == [[False, True, True], [True, False, True]]
        return
    a, b = (diagnostics(p, src) for p in paths)
    if name == "together value":
        # Compare Lean's type errors, not downstream names of uncompiled functions.
        a, b = ([m for m in errors if "OfNat Unit 5" in m[2]] for errors in (a, b))
    assert a == b and a, (name, a, b)
    if name == "together value":
        return
    [(line, col, message)] = a
    assert src.splitlines()[line - 1][col:].startswith("scenario"), (name, message)
    assert message.startswith(f'the rules do not meet the scenario "{name}"\nafter '), message
    if name in {"one order fails", "second branch"}:
        expected = "red" if name == "one order fails" else "green"
        [(order, state)] = [(o, end) for o, end in record("red", ["green", "red"]) if end != expected]
        assert "the rules give: Beacon.Colour." + state in message
        assert message.endswith(", ".join(str(i + 1) for i in order))
    for label, detail in {"two orders": "2, 1; then 2, 1", "unchanged": "1, 2, 3",
                          "fixture first": "run fixtures separately", "later assertion": "expect (← returned)",
                          "mode": "no one list", "entry failure": "after 1 steps: <stdin>",
                          "12 toggles": "more different models"}.items():
        if name == label:
            assert detail in message, message


def check_rules():
    checks = []
    for form, eq, beq, printable in product(["proposition", "directEquality", "boolean", "explicitHelper"],
                                             *[["true", "false"]] * 3):
        holds = beq if form in {"boolean", "explicitHelper"} else eq
        values = holds == "false" and printable == "true" and form in {"directEquality", "explicitHelper"}
        checks.append(f"example : comparison ⟨.{form},{eq},{beq},{printable}⟩ "
                      f"({holds},{str(values).lower()}) := by unfold comparison; decide")
    for assertion, orders in product([True, False], [[], [[2, 1]], [[2, 1], [1, 2]]]):
        suffix = ""
        if assertion and orders:
            suffix = "\n  when the steps taken together happen in the order " + "; then ".join(
                ", ".join(map(str, order)) for order in orders)
        text = json.dumps("after 3 steps: failed" + suffix)
        checks.append(f'example : pathMessage ⟨3,"failed",{orders},{str(assertion).lower()}⟩ '
                      f'{text} := by unfold pathMessage; decide')
    compile_source(os.pathsep.join(map(str, [reference, book / ".lake/build/lib/lean"])),
                   "import ReglurSpec.Language\nopen ReglurSpec.Recording\n" + "\n".join(checks), 0)
    print(f"Published comparison and pathMessage: {len(checks)} decisions matched")


if __name__ == "__main__":
    html = (book / "reglur.html").read_text(encoding="utf8")
    catalog = json.loads(html.split('id="book">')[1].split("</script>")[0])["catalog"]
    [entry] = [e for e in catalog if e["id"] == "ReglurSpec.Recording.pathMessage"]
    [source] = re.findall(r"```lean\n(.*?)\n```", entry["description"], re.S)
    assert source == (here / "Beacon.lean").read_text(encoding="utf8").strip()
    check_rules()
    cases = [(name, src, first_reading[name]) for name, src in variants(source)]
    cases.extend(extra_cases(source))
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(compare, cases))
    ok = sum(valid for _, _, valid in cases)
    print(f"Beacon: both compilers matched {ok} script sets and {len(cases)-ok} rejections")
    mill, invalid = published()
    a, b = (diagnostics(p, mill.replace("end Mill", invalid + "\nend Mill")) for p in paths)
    assert a == b and len(a) == 15
    print("Mill: 15 declaration diagnostics matched in both full compilers")
