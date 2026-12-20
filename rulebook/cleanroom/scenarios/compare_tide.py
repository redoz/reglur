"""Elaborate the published Tide example and mutations on each isolated Lean path."""
import json
import os
import re
from itertools import product

from compare import book, here, reference, compile_source
from compare_helpers import paths
from tide_reading import cases, extras


def published():
    html = (book / "reglur.html").read_text(encoding="utf8")
    catalog = json.loads(html.split('id="book">')[1].split("</script>")[0])["catalog"]
    [entry] = [e for e in catalog if e["id"] == "ReglurSpec.Recording.scenarioStage"]
    [source] = re.findall(r"```lean\n(.*?)\n```", entry["description"], re.S)
    assert source == (here / "Tide.lean").read_text(encoding="utf8").strip()
    return source.split("end Tide")[0] + extras


# Correction after Lean feedback, including numeral inference and do notation.
revised = {
    "body": ("OfNat", "42"), "observer": ("OfNat", "4"),
    "condition": ("type", "expect"), "helper": ("OfNat", "2"),
    "message": ("OfNat", "1"), "failure": ("OfNat", "0"),
    "argument": ("argument", "(amount"), "noRead": (None, None),
    "missing": ("syntax", ""),
}

more = [
    ("nested", 'do\n  expect ((← returned) = "high")', "type", '"high"'),
    ("bool", 'do\n  expect (← returned) == "high"', "type", '"high"'),
    ("left", 'do\n  expect 2 = "two"', "OfNat", "2"),
    ("list", "do\n  expect (← announced) = [1]", "OfNat", "1"),
    ("lifted", "do\n  expect (← see gauge)", "type", "expect"),
    ("badRead", "do\n  expect (← see foreignGauge) = 2", "type", "foreignGauge"),
    ("unknown", "do\n  expect (← returned) = missingLevel", "Unknown identifier", "missingLevel"),
    ("ascribed", "expectThat (2 : Nat)", "type", "(2"),
    ("unprintable", "do\n  expect hidden = hidden", "Decidable", "expect"),
    ("noDecision", "do\n  expect opaqueLevel = opaqueLevel", "Decidable", "expect"),
    ("purePrinter", 'verify (checkEqual "depth" hidden hidden)', "Repr", "checkEqual"),
    ("pureEquality", 'verify (checkEqual "depth" opaqueLevel opaqueLevel)', "Decidable", "checkEqual"),
    ("badType", "times (α := String) 2 reading", "type", "reading"),
    ("badView", "do\n  let _ ← see (View := String) gauge", "type", "gauge"),
    ("zeroGroup", "times 0 (together reading)", "type", "reading"),
    ("named", """do
  times (Model := Model) (Action := Action) (Returned := Nat) (Announced := String) (α := Nat) 2 reading
  let n ← see (View := Nat) gauge
  expectEqual (α := Nat) n 2
  verify (check (what := "low") (holds := true))
  verify (checkEqual (α := Nat) "high" (← returned (Model := Model)) 2)
  let _ ← announced (Announced := String)
  times 0 (fail (α := Nat) "offline")
  times 0 (quickly (α := Nat) reading)""", None, None),
]


def errors(path, source):
    return [(m["pos"]["line"], m["pos"]["column"], " ".join(m["data"].split()))
            for m in compile_source(path, source, 1) if m["severity"] == "error"]


def comparison(head, tagged):
    source = head
    expected = []
    for label, body, cause, token in cases + more:
        cause, token = revised.get(label, (cause, token))
        prefix = f'@[scenario "{label}"] ' if tagged else ""
        declaration = f"{prefix}def trial_{label} : Scenario Unit := {body}"
        start = source.count("\n") + 1
        source += declaration + "\n\n"
        if cause:
            index = declaration.index(" := ") + 4
            offset = declaration.index(token, index) if token else len(declaration)
            before = declaration[:offset]
            expected.append((label, start, start + before.count("\n"), len(before.split("\n")[-1]), cause))
        elif tagged and label in ("noRead", "absent", "empty", "unused"):
            expected.append((label, start, start, 2, "the rules do not meet"))
    source += 'declare_rulebook "Tide"\nend Tide\n'
    outcomes = []
    for path in paths:
        messages = errors(path, source)
        assert not any("cannot evaluate" in msg for _, _, msg in messages), messages
        results = []
        for label, start, line, col, cause in expected:
            matches = [(l, c, msg) for l, c, msg in messages if start <= l <= line]
            assert matches, (path, label, messages)
            l, c, msg = min(matches, key=lambda error: error[:2])
            assert (line, col) == (l, c), (path, label, line, col, l, c, msg)
            if cause == "type":
                assert "type mismatch" in msg.lower(), (label, msg)
            elif cause == "argument":
                assert "Invalid argument name" in msg, msg
            elif cause == "syntax":
                assert "expected term" in msg, msg
            else:
                assert cause in msg, (label, msg)
            results.append((l, c, msg.split(" Hint:")[0].split(" in the application")[0]))
        for l, c, msg in messages:
            assert any(start <= l <= line for _, start, line, _, _ in expected), (l, c, msg)
        outcomes.append(results)
    for first, second in zip(*outcomes, strict=True):
        assert first == second, (first, second)
    return len(expected)


def accepted(head):
    body = next(body for label, body, *_ in more if label == "named")
    source = head + f"""
@[scenario "Named"] def named : Scenario Unit := {body}
declare_rulebook "Tide"
#eval IO.println (Lean.toJson (rulebook.scripts.map fun s => (s.name, s.steps.map (·.thorough)))).compress
end Tide
"""
    for path in paths:
        [scripts] = [json.loads(m["data"]) for m in compile_source(path, source, 0)
                     if m["severity"] == "information"]
        assert scripts == [["Rising water", [False, False]], ["Named", [False, False]]], scripts


def dependencies(head):
    source = head + """
def badHelper : Scenario Unit := verify false
def relay : Scenario Unit := times 0 badHelper
@[scenario "Dependent"] def dependent : Scenario Unit := relay
@[scenario "Independent"] def separate : Scenario Unit := do
  times 2 reading
  checkLevel 3
@[scenario "Printable"] def printed : Scenario Unit := verify (checkEqual "depth" 1 2)
@[scenario "Incomplete"] def incomplete : Scenario Unit := sorry
declare_rulebook "Tide"
#eval IO.println (Lean.toJson (rulebook.scripts.map (·.name))).compress
end Tide
"""
    for path in paths:
        messages = compile_source(path, source, 1)
        [titles] = [json.loads(m["data"]) for m in messages if m["severity"] == "information"]
        assert titles == ["Rising water"], titles
        failures = sorted((m["pos"]["line"], " ".join(m["data"].split()))
                          for m in messages if m["severity"] == "error")
        assert len(failures) == 4, failures
        bad, separate, printed, incomplete = failures
        assert "Option String" in bad[1] and "verify false" in source.splitlines()[bad[0]-1]
        assert '"Independent" after 2 steps:' in separate[1] and "expected: 3 the rules give: 2" in separate[1]
        assert '"Printable" after 0 steps: depth expected: 2 the rules give: 1' in printed[1]
        assert "cannot evaluate" in incomplete[1] and "incomplete" in source.splitlines()[incomplete[0]-1]


def decisions():
    src = """import ReglurSpec.Language
open ReglurSpec.Recording
def stages := rules_for% [scenarioStage]
def supports := rules_for% [equalityChecks]
def sites := rules_for% [conditionLocation]
def args := rules_for% [helperArgument]
def blocked := rules_for% [blockedByBody]
def helpers : List LocalDefinition := [
  ⟨"dependent", ["relay"], false⟩, ⟨"relay", ["badHelper"], false⟩,
  ⟨"badHelper", [], true⟩, ⟨"separate", ["reading"], false⟩,
  ⟨"recursive", ["recursive"], false⟩]
#guard blocked.permits (helpers, "dependent") true
#guard blocked.permits (helpers, "relay") true
#guard blocked.permits (helpers, "badHelper") true
#guard blocked.permits (helpers, "separate") false
#guard blocked.permits (helpers, "recursive") false
"""
    for a, b, c in product([True, False], repeat=3):
        triple = ",".join(map(json.dumps, (a, b, c)))
        stage = "bodyError" if not a else "helper" if not b else "wrongSignature" if not c else "record"
        values = ",".join(map(json.dumps, (a, b and c, a and c)))
        src += f"#guard stages.permits ⟨{triple}⟩ .{stage}\n#guard supports.permits ⟨{triple}⟩ ({values})\n"
    for form, problem in product(["«expect»", "expectThat"], ["operand", "notProposition", "undecidable"]):
        site = "argument" if problem == "operand" else "expectation" if form == "«expect»" else (
            "helper" if problem == "undecidable" else "argument")
        src += f"#guard sites.permits (.{form},.{problem}) .{site}\n"
    for helper, own in dict(times="α count steps", quickly="α steps", together="steps", see="View observer",
                            returned="", announced="", fail="α message", verify="verdict",
                            expectThat="condition otherwise", expectEqual="α actual expected",
                            check="what holds", checkEqual="α what actual expected").items():
        names = own.split()
        if not helper.startswith("check"):
            names += ["Model", "Action", "Returned", "Announced"]
        for name in names + ["amount", "X", "M"]:
            src += f'#guard args.permits (.{helper},"{name}") {json.dumps(name in names)}\n'
    for path in paths:
        search = os.pathsep.join(map(str, [path, book / ".lake/build/lib/lean"])) if path == reference else path
        compile_source(search, src, 0)
    return src.count("#guard")


if __name__ == "__main__":
    head = published()
    ordinary = comparison(head, False)
    tagged = comparison(head, True)
    accepted(head)
    dependencies(head)
    print(f"Tide: both compilers matched {ordinary} helper and {tagged} tagged diagnostics, "
          f"two recordings, dependency recovery and {decisions()} executable decisions")
