from concurrent.futures import ThreadPoolExecutor
from itertools import combinations, permutations
import json
import os
import re
from compare import compile_source, here, paths, root
from priority_reading import revised


def change(s, error):
    old, new = {
        "title": ("{amount}", "{width}"),
        "orphan": ("@[action] structure", "structure"),
        "implicit": ("(amount : Nat)", "{amount : Nat}"),
        "missing": ("@[handler]", ""),
        "key": ("  shortest := 2", "  badField := 2"),
        "blank": ('"upper"', '""'),
        "code": ("def downstream", "def Far.upstream"),
        "display": ('"lower"', '"upper"'),
        "slow": ("slow := true", "slow := uncertain"),
        "view": ("Observer Model Gauge where\n  name := \"lower\"", "Observer Model Nat where\n  name := \"lower\""),
        "longest": ("longest := 8", "longest := lostMaximum"),
        "laws": ("laws := []", "laws := lostChecks"),
        "shortest": ("shortest := 2", "shortest := lostMinimum"),
    }[error]
    assert old in s, error
    s = s.replace(old, new)
    if error == "slow":
        s = s.replace("namespace Canal", "namespace Canal\nopaque uncertain : Bool")
    if error == "view":
        s = s.replace("sees m := ⟨m.level⟩\n\ndeclare_rulebook", "sees m := m.level\n\ndeclare_rulebook")
    return s


def variants(source):
    for group in [["title", "implicit", "missing", "laws"], ["orphan", "implicit", "key"],
                  ["blank", "code", "slow", "laws", "key"], ["code", "display", "slow"],
                  ["view", "code", "slow", "laws"], ["longest", "laws", "shortest"]]:
        for a, b in combinations(group, 2):
            yield (a, b), change(change(source, a), b)


reasons = {
    "title": ("action \"", "width"),
    "orphan": ("handler]", "structure tagged"),
    "implicit": ("declare_actions", "explicit"),
    "missing": ("declare_actions", "handler"),
    "key": ("badField", "unknown rulebook field"),
    "blank": ("declare_rulebook", "nonblank"),
    "code": ("declare_rulebook", "duplicate observer name"),
    "display": ("declare_rulebook", "duplicate observer display name"),
    "slow": ("declare_rulebook", "slow flag"),
    "view": ("declare_rulebook", "structure"),
    "longest": ("lostMaximum", "Unknown identifier"),
    "laws": ("lostChecks", "Unknown identifier"),
    "shortest": ("lostMinimum", "Unknown identifier"),
}


def cases(s):
    for pair, src in dict(variants(s)).items():
        yield src, *reasons[revised(pair)]

    for role in ["action", "fixture"]:
        step = s.replace('action "Raise', role + ' "Raise')
        yield step.replace("{amount}", "{width} {"), role + ' "', "closed|unbalanced"
        yield step.replace("{amount}", "{width} {height}"), role + ' "', "width"
        bad = change(step, "implicit").replace(
            "Reglur.Outcome Model Nat String :=\n  ⟨amount, [], ⟨m.level + amount⟩⟩",
            "Nat := m.level + amount")
        yield bad, "declare_actions", "Outcome"
        other = "fixture" if role == "action" else "action"
        yield step.replace(role + ' "Raise by {amount}"', role + ", " + other + ' "{width}"'), \
            other + ' "', "both|multiple"
    yield s.replace('action "Raise by {amount}"', 'action, handler'), "handler]", "structure tagged"
    extra = change(s, "implicit").replace("(request : Lower)", "(request : Lower) (_ : Nat)")
    yield extra, "declare_actions", "explicit"
    start = extra.index("@[action \"")
    request = extra.index("@[action] structure")
    handler = extra.index("@[handler]")
    reversed_steps = extra[:start] + extra[request:handler] + extra[start:request] + extra[handler:]
    yield reversed_steps, "declare_actions", "handler"
    yield change(s, "code").replace('"lower"', '"lo" ++ "wer"'), "declare_rulebook", "written out"
    yield change(s, "code").replace('"lower"', '""'), "declare_rulebook", "nonblank"
    yield change(s, "slow").replace('name := "upper"', 'name := "upper"\n  slow := uncertain').replace(
        '"lower"', '""'), "declare_rulebook", "slow flag"
    yield change(s, "blank").replace("Model Nat String", "Model Nat (Option (Option Nat))"), \
        "declare_rulebook", "nested|adjacent|Option"
    yield change(s, "blank").replace("declare_rulebook", "@[observer] def invalid := true\ndeclare_rulebook"), \
        "declare_rulebook", "expected observer|definition of type"
    outside = s.replace("namespace Canal",
        '@[invariant "External"] def outside (n : Nat) : Prop := n = n\nnamespace Canal').replace(
        "declare_rulebook", '@[scenario "Canal", illustrates [outside]] def demo : Scenario Unit := pure ()\ndeclare_rulebook')
    yield change(outside, "blank"), "declare_rulebook", "nonblank"
    yield change(outside, "laws"), "declare_rulebook", "outside the book"
    prefix = s.split('  longest :=')[0]
    for values in [
        {"laws": "42", "longest": '"eight"', "shortest": "false"},
        {"pickAction": "false", "randomScenarios": '"five"', "laws": "unknownLaws"},
    ]:
        for order in permutations(values):
            body = "".join(f"  {field} := {values[field]}\n" for field in order)
            term = values[order[0]]
            reason = {"42": "synthInstanceFailed", "unknownLaws": "unknownIdentifier"}.get(term, "Type mismatch")
            yield prefix + body + "end Canal", term, reason


def check(case):
    src, marker, reason = case
    line, col = next((i, text.index(marker)) for i, text in enumerate(src.splitlines(), 1) if marker in text)
    for path in paths:
        ok, out = compile_source(src, path)
        error = next((x for x in out.splitlines() if re.match(r"<stdin>:\d+:\d+: error", x)), "")
        if ok or "PANIC" in out or not error.startswith(f"<stdin>:{line}:{col}:") or not re.search(reason, error, re.I):
            raise ValueError((path, marker, line, col, reason, error, src[-350:]))


def check_rules():
    checks = []
    def example(name, data, issue):
        checks.append(f"example : {name} {data} (some .{issue}) := by unfold {name}; decide")
    for handler, priority in [("false", "scope conflict kind braces unknownInput"),
                              ("true", "scope definition parameters request conflict secondHandler")]:
        for earlier, later in combinations(priority.split(), 2):
            example("firstAttributeIssue", f"⟨{handler}, [.{later}, .{earlier}]⟩", earlier)
    for earlier, later in combinations("missingHandler model result wrongModel handlerArity".split(), 2):
        example("firstStepIssue", f"[⟨[.{later}, .{earlier}], [[.implicitInput]], true⟩]", earlier)
    for earlier, later in combinations("implicitInput anonymousInput dependentType modelDefault".split(), 2):
        example("firstStepIssue", f"[⟨[], [[.{later}, .{earlier}]], true⟩]", earlier)
        example("firstStepIssue", f"[⟨[], [[.{later}], [.{earlier}]], true⟩, ⟨[.model], [], false⟩]", later)
    for earlier, later in combinations("fieldName annotation observerType modelAnnotation interfaceType".split(), 2):
        example("firstBookIssue", f"⟨[.{later}, .{earlier}], [[.blank]], true, true, [`laws]⟩", earlier)
    for earlier, later in combinations("displayLiteral blank code display slow view".split(), 2):
        example("firstBookIssue", f"⟨[], [[.{later}, .{earlier}]], true, true, [`laws]⟩", earlier)
        example("firstBookIssue", f"⟨[], [[.{later}], [.{earlier}]], true, true, [`laws]⟩", later)
    example("firstBookIssue", "⟨[], [], true, true, [`laws]⟩", "chapter")
    example("firstBookIssue", "⟨[], [], false, true, [`laws]⟩", "illustration")
    for a, b in permutations("laws longest shortest randomScenarios pickAction".split(), 2):
        checks.append(f"example : firstBookIssue ⟨[], [], false, false, [`{a}, `{b}]⟩ "
                      f"(some (.value `{a})) := by unfold firstBookIssue; decide")
    path = os.pathsep.join(map(str, [paths[0], root / "rulebook/.lake/build/lib/lean"]))
    ok, out = compile_source("import ReglurSpec.Language\nopen ReglurSpec.Authoring\n" + "\n".join(checks), path)
    if not ok:
        raise ValueError(out[:450])
    print(f"Published attribute, signature and book priorities: {len(checks)} decisions matched")


def published():
    html = (root / "rulebook/reglur.html").read_text(encoding="utf8")
    catalog = json.loads(html.split('id="book">')[1].split("</script>")[0])["catalog"]
    [item] = [e for e in catalog if e["id"] == "ReglurSpec.Authoring.firstBookIssue"]
    [src] = re.findall(r"```lean\n(.*?)\n```", item["description"], re.S)
    assert src == (here / "Canal.lean").read_text(encoding="utf8").strip()
    return src


if __name__ == "__main__":
    source = published()
    check_rules()
    for path in paths:
        ok, out = compile_source(source + "\n#guard Canal.rulebook.longest == 8 && Canal.rulebook.shortest == 2", path)
        if not ok:
            raise ValueError(out[:450])
    trials = list(cases(source))
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(check, trials))
    print(f"Canal: both compilers accepted the published book and matched {len(trials)} first errors by reason and position")
