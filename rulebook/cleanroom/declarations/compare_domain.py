from concurrent.futures import ThreadPoolExecutor
from itertools import product
import json
import os
import re
from compare import compile_source, here, paths, root
from domain_reading import expected


def cases(s):
    yield "original", s
    for label, declaration in {
        "value record": "@[value] structure Tag where\n  n : Nat",
        "value function": "@[value] def tag (n : Nat) := n",
        "value alias": "@[value] abbrev Tag := Nat",
        "value family": "@[value] structure Tag (X : Type) where\n  n : X",
        "entity choice": "@[entity code] inductive Tree where | oak",
        "entity family": "@[entity id] structure Tag (X : Type) where\n  id : X",
        "missing key": "@[entity id] structure Tag where\n  n : Nat",
        "calculated key": "structure Tag where\n  n : Nat\ndef Tag.id (t : Tag) := t.n\nattribute [entity id] Tag",
        "key alias": "abbrev Code := Nat\n@[entity id] structure Tag where\n  id : Code",
        "domain choice": "@[domain] inductive Trees where | oak",
        "empty": "@[domain] structure Empty where",
        "nonlist": "@[domain] structure Count where\n  n : Nat",
        "not entity": "@[domain] structure Count where\n  xs : List Stage",
        "twice": "@[domain] structure Count where\n  xs : List Bird\n  ys : List Bird",
        "list alias": "abbrev Flock := List Bird\n@[domain] structure Count where\n  xs : Flock",
        "domain order": "@[domain] structure Count where\n  xs : List Stage\n  n : Nat",
        "nonfield": "def Bird.status (b : Bird) := b.stage\n@[lifecycle Bird.status] def more := growth",
        "nonentity owner": "structure Tag where\n  stage : Stage\n@[lifecycle Tag.stage] def more := 0",
        "wrong enumeration": "@[lifecycle Bird.ring] def more : Reglur.Lifecycle Nat := ⟨0, [], []⟩",
        "exit before unreachable": "@[lifecycle Bird.stage] def more : Reglur.Lifecycle Stage := ⟨.chick, [], []⟩",
        "terminal before exit": "@[lifecycle Bird.stage] def more : Reglur.Lifecycle Stage := ⟨.chick, [.released], [(.released,.chick)]⟩",
        "local invalid": "@[local domain] structure Label where\n  n : Nat",
        "local duplicate": "attribute [local value] Stage",
        "duplicate": "@[value, entity n] structure Label where\n  n : Nat",
        "invalid duplicate": "@[value, entity missing] structure Label where\n  n : Nat",
        "inherited": "@[entity code] structure Box extends Nest where\n  size : Nat",
        "opaque relation": "@[relationship .manyToOne] axiom possible : Bird → Nest → Prop",
        "quoted key": "@[entity «tag.id»] structure Label where\n  «tag.id» : Nat\n"
                      "@[domain] structure Labels where\n  tags : List Label\n"
                      "example : ¬ domain_valid% (Labels.mk [⟨1⟩,⟨1⟩]) [] := by decide",
        "constructor": "@[domain] structure Count where\n  make ::\n  birds : List Bird\n"
                       "example : domain_valid% (Count.make []) [] := by decide",
        "history": "example : ¬ growth.Allows .released .released := by decide\n"
                   "example : growth.ValidHistory [.chick, .chick, .fledged, .released, .released] := by decide",
    }.items():
        yield label, s.replace("end Aviary", declaration + "\nend Aviary")
    bounds = "(per bird := .exactly 1) (per home := .between 0 4)"
    for name in ("manyToOne", "oneToOne", "oneToMany", "manyToMany", "unknown"):
        yield name, s.replace(bounds, "." + name)
    yield "bare", s.replace(" " + bounds, "")
    for label, old, new in [
        ("named", bounds, "(per bird := .any) (per home := .atLeast 2)"),
        ("wrong names", "per bird", "per nest"),
        ("range", ".between 0 4", ".between 5 4"),
        ("both ranges", bounds, "(per bird := .between 8 3) (per home := .between 5 4)"),
        ("expression", ".exactly 1", ".exactly (1+1)"),
        ("missing number", ".between 0 4", ".between 0"),
        ("unknown bound", ".between 0 4", ".under 4"),
        ("extra number", ".exactly 1", ".any 1"),
        ("first endpoint", "(bird : Bird) (home : Nest) : Prop := bird.nest = home.code",
         "(bird : Stage) (home : Nat) : Prop := True"),
        ("implicit", "(bird : Bird)", "{bird : Bird}"),
        ("unregistered", "(home : Nest) : Prop := bird.nest = home.code", "(home : Nat) : Prop := bird.nest = home"),
        ("not prop", "Prop := bird.nest =", "Bool := bird.nest =="),
        ("extra", "(home : Nest)", "(home : Nest) (_ : Nat)"),
        ("short", "(home : Nest) : Prop := bird.nest = home.code", ": Prop := bird.nest = 0"),
        ("alias", "@[relationship", "abbrev Resident := Bird\n@[relationship"),
        ("anonymous", "(bird : Bird) (home : Nest) : Prop := bird.nest = home.code", "(_ : Bird) (_ : Nest) : Prop := True"),
        ("wrong field", "Bird.stage", "Bird.ring"),
        ("not lifecycle", "def growth : Reglur.Lifecycle Stage where", "def growth : Nat := 0\n/-"),
        ("wrong state", "Bird.stage", "Nest.code"),
        ("unreachable", "(.chick, .fledged)", "(.chick, .released)"),
        ("outgoing", "terminal := [.released]", "terminal := [.chick, .released]"),
        ("no exit", "terminal := [.released]", "terminal := []"),
        ("cycle", "(.fledged, .released)", "(.fledged, .released), (.fledged, .chick)"),
        ("no tag", "@[value]\n", ""),
        ("repeated edge", "(.chick, .fledged)", "(.chick, .fledged), (.chick, .fledged)"),
        ("repeated terminal", "[.released]", "[.released, .released]"),
    ]:
        text = s.replace(old, new)
        if label == "alias":
            text = text.replace("(bird : Bird)", "(bird : Resident)")
        if label == "anonymous":
            text = text.replace(bounds, ".manyToOne")
        if label == "not lifecycle":
            text = text.replace("end Aviary", "-/\nend Aviary")
        yield label, text
    bad = s.replace("(home : Nest)", "(home : Stage)").replace("bird.nest = home.code", "True")
    yield "invalid target and names", bad.replace("per home", "per tree")
    yield "range and target", bad.replace(".between 0 4", ".between 5 4")
    yield "names and range", s.replace("per home", "per tree").replace(".between 0 4", ".between 5 4")
    yield "bad field and life", s.split("@[lifecycle")[0] + "@[lifecycle Bird.lost] def growth := 1\nend Aviary"


def published():
    html = (root / "rulebook/reglur.html").read_text(encoding="utf8")
    catalog = json.loads(html.split('id="book">')[1].split("</script>")[0])["catalog"]
    [entry] = [e for e in catalog if e["id"] == "ReglurSpec.Validation.Snapshots.domainType"]
    [source] = re.findall(r"```lean\n(.*?)\n```", entry["description"], re.S)
    assert source == (here / "Aviary.lean").read_text(encoding="utf8").strip()
    return source


errors = {
    "structure or inductive": ["value function", "value alias"],
    "without parameters": ["value family", "entity family"],
    "identity field": ["entity choice", "missing key", "calculated key", "inherited", "invalid duplicate"],
    "needs a structure": ["domain choice"],
    "List of entities": ["nonlist", "list alias", "local invalid"],
    "Stage` must be tagged": ["not entity", "domain order", "invalid target and names", "range and target", "first endpoint"],
    "more than one list": ["twice"],
    "Nat` must be tagged": ["unregistered"],
    "Resident` must be tagged": ["alias"],
    "unexpected": ["oneToOne", "oneToMany", "manyToMany", "unknown", "bare", "expression",
                   "extra number", "unknown bound", "missing number"],
    "name both arguments": ["wrong names", "names and range"],
    "minimum number": ["range", "both ranges"],
    "two explicit entities": ["implicit", "not prop", "extra", "short"],
    "for this lifecycle": ["wrong field", "wrong state"],
    "Reglur.Lifecycle": ["not lifecycle"],
    "not a field": ["nonfield"],
    "field of an entity": ["nonentity owner"],
    "enumeration": ["wrong enumeration"],
    "unreachable": ["unreachable"],
    "terminal state": ["outgoing", "terminal before exit"],
    "needs an outgoing": ["no exit", "exit before unreachable"],
    "Bird.lost": ["bad field and life"],
    "local or scoped": ["local duplicate"],
    "domain annotation": ["duplicate"],
}
reason = {name: message for message, names in errors.items() for name in names}


def probe(case):
    label, src = case
    locations = []
    for path in paths:
        ok, text = compile_source(src, path)
        if ok != (label not in reason):
            raise ValueError((label, path, text[:400]))
        if not ok:
            first = re.search(r":(\d+):(\d+): error.*", text)
            if not first or reason[label] not in first[0]:
                raise ValueError((label, path, text[:400]))
            line, col = map(int, first.groups())
            locations.append((line, col))
            token = src.splitlines()[line - 1][col:]
            if reason[label] != "unexpected":
                marker = {"both ranges": ".between 8", "range": ".between 5",
                          "bad field and life": "Bird.lost"}.get(label)
                if marker:
                    assert token.startswith(marker), (label, token)
                else:
                    assert re.match(r"(value|entity|domain|relationship|lifecycle)\b", token), (label, token)
    assert locations[:1] == locations[1:], (label, locations)


def decisions():
    checks = []

    def check(rule, argument, result):
        checks.append(f"example : {rule} {argument} {result} := by unfold {rule}; decide")

    def issue(name):
        return f"(some .{name})" if name else "none"

    def args(*values):
        return "⟨" + ", ".join(json.dumps(x) if isinstance(x, bool) else x for x in values) + "⟩"

    for form, valid in [("entity id", True), ("entity", False), ("value", True), ("domain id", False),
                        ("lifecycle id", True), ("relationship . manyToOne", True),
                        ("relationship . oneToOne", False), ("relationship", False)] + [
            (f"relationship ( per id := . {bound} ) ( per id := . any )", ok)
            for bound, ok in [("any", True), ("any n", False), ("atLeast n", True), ("atMost n", True),
                              ("exactly n", True), ("between n n", True), ("between n", False), ("under n", False)]]:
        tokens = [{"id": ".identifier", "n": ".numeral"}.get(t, f'.word "{t}"') for t in form.split()]
        check("annotationSyntax", "[" + ", ".join(tokens) + "]", json.dumps(valid))
    for cause, location in [("grammar", "token"), ("unknownField", "field"), ("sourceRange", "firstBound"),
                            ("targetRange", "secondBound"), ("argumentNames", "attribute"), ("scope", "attribute")]:
        check("annotationLocation", "." + cause, "." + location)
    for kind, problem in [(".value", None), (".entity false", "identity"), (".entity true", None),
                          (".snapshot []", None), (".snapshot [.unregistered, .other]", "entityExpected"),
                          ('.snapshot [.collection "Bird", .collection "Bird", .other]', "repeatedCollection"),
                          (".snapshot [.other, .unregistered]", "listField")]:
        for ind, closed in product([True, False], repeat=2):
            check("domainType", args(ind, closed, True, kind),
                  issue("inductiveType" if not ind else "closedType" if not closed else problem))
    for binary, source, target, ordered, left, right in product([True, False], repeat=6):
        bound = lambda valid: ".any" if valid else "(.between 8 3)"
        limits = f".named {json.dumps(ordered)} {bound(left)} {bound(right)}"
        checks_in_order = [(binary, "signature"), (source and target, "entityExpected"),
                           (ordered, "argumentNames"), (left, "sourceRange"), (right, "targetRange")]
        check("relationshipDeclaration", args(binary, source, target, limits),
              issue(next((why for ok, why in checks_in_order if not ok), None)))
    for content, globally, prior in product([None, "identity"], [True, False], [True, False]):
        check("annotationResult", args(issue(content), globally, prior),
              issue(content or ("scope" if not globally else "duplicate" if prior else None)))
    faults = ["unknownField", "owner", "projection", "lifecycleType", "stateType", "enumeration", "unknownState"]
    for i, problem in enumerate(faults):
        check("lifecycleDeclaration", args(*[j < i for j in range(len(faults))], "[]", "[]"), issue(problem))
    for edges, states, problem in [("[.leavesTerminal, .unreadable]", "[]", "terminalEdge"),
                                   ("[.unreadable, .leavesTerminal]", "[]", "unknownState"),
                                   ("[]", "[⟨true,false,false⟩,⟨false,false,false⟩]", "missingExit"),
                                   ("[]", "[⟨false,false,false⟩]", "unreachable"),
                                   ("[.allowed]", "[⟨true,true,false⟩]", None)]:
        check("lifecycleDeclaration", args(*([True]*7), edges, states), issue(problem))
    src = "import ReglurSpec.Snapshots\nopen ReglurSpec.Validation.Snapshots\n" + "\n".join(checks)
    for path in paths:
        ok, text = compile_source(src, os.pathsep.join(map(str, [path, root / "rulebook/.lake/build/lib/lean"]))
                                  if path == paths[0] else path)
        if not ok:
            raise ValueError(text[:600])
    print(f"{len(checks)} published grammar, precedence and location decisions matched")


if __name__ == "__main__":
    inputs = dict(cases(published()))
    assert expected.keys() <= inputs.keys() and reason.keys() <= inputs.keys()
    print("First-reading corrections:", ", ".join(k for k, v in expected.items() if v != (k not in reason)))
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(probe, inputs.items()))
    print(f"Aviary: {len(inputs)-len(reason)} accepted, {len(reason)} rejected at matching positions and causes")
    decisions()
