"""Compile the same authored sessions against both generators and compare name boundaries."""
from copy import deepcopy
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from compare import csharp, here, lean, root, rust, vocabulary
from compare_hosts import reference, run
from declarations import declarations
import hosts
from methods import CSHARP_KEYWORDS, RUST_KEYWORDS, identifier, methods, spelling, type_name


def published():
    html = (root / "rulebook/reglur.html").read_text(encoding="utf8")
    catalog = json.loads(html.split('id="book">')[1].split("</script>")[0])["catalog"]
    for name, rule in [("Indexing", "escaping"), ("Schema", "availableMethods")]:
        [entry] = [e for e in catalog if e["id"] == "ReglurSpec.Protocol.Vocabulary." + rule]
        blocks = dict(re.findall(r"```(\w+)\n(.*?)\n```", entry["description"], re.S))
        for language, extension in [("lean", "lean"), ("csharp", "cs"), ("rust", "rs")]:
            if blocks[language] != (here / f"{name}.{extension}").read_text(encoding="utf8").strip():
                raise ValueError(f"Republish {name}.{extension}")
        file = vocabulary(name, blocks["lean"])
        if vocabulary(name, blocks["lean"], path=root / "rulebook/independent/.lake/build/lib/lean") != file:
            raise ValueError(f"{name}: Lean compilers disagree on names")
        yield name, file


def check_spelling():
    words = sorted(CSHARP_KEYWORDS | RUST_KEYWORDS |
                   {"self", "Self", "crate", "super", "record", "file", "required", "scoped", "Match", "Type"})
    inputs = []
    expected = []
    for target in ("csharp", "rust"):
        for role in ("input", "method", "field", "variant", "typeName"):
            for word in words:
                inputs.append(f'identifier .{target} .{role} "{word}"')
                if role == "typeName":
                    result = type_name(word, target)
                elif role == "variant":
                    result = identifier(spelling(word, "csharp"), target)
                elif role == "input" and target == "csharp":
                    result = identifier(word, target)
                else:
                    result = spelling(word, target)
                expected.append(result)
    source = "import ReglurSpec.Vocabulary\nopen Lean ReglurSpec.Protocol.Vocabulary\n"
    source += "set_option maxRecDepth 8192\nset_option maxHeartbeats 0\n"
    source += "#eval IO.println (toJson #[" + ",\n".join(inputs) + "]).compress\n"
    paths = [root / ".lake/build/lib/lean", root / "rulebook/.lake/build/lib/lean"]
    p = subprocess.run([lean, "--stdin"], input=source, cwd=here, encoding="utf8", capture_output=True,
                       env=dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths))), timeout=90)
    if p.returncode:
        raise ValueError(p.stdout + p.stderr)
    for expr, want, got in zip(inputs, expected, json.loads(p.stdout), strict=True):
        if want != got:
            raise ValueError(f"{expr}: {want} vs {got}")
    print(f"Published identifier rule matched {len(inputs)} native spellings")


def exchanges(name, file):
    hello = {"hello": {"fingerprint": file["fingerprint"], "protocol": 2}}
    messages = [hello, {"start": {"scenario": "Names", "run": "names", "within": 5000}}]
    answers = [hello, "started"]

    def step(action, item, notices):
        messages.append({"perform": {"action": action, "thorough": True, "within": 5000}})
        views = [{"observer": "last match", "view": item}] if name == "Indexing" else []
        answers.append({"performed": {"returned": item, "announced": notices, "sightings": views}})

    if name == "Indexing":
        for scope in ["self", {"module": {"crate": "public", "super": True}}]:
            item = {"class": scope, "type": "enum", "event": 7}
            step({"match": item}, item, [item])
            step({"self": {"ref": True, "params": "trait"}}, item, [{**item, "type": "trait"}])
        invalid = [{"r#match": item}, {"match": {"@class": scope, "type": "enum", "event": 7}},
                   {"match": {**item, "class": "Self_"}}, {"self_": {"ref": False, "params": ""}}]
    else:
        item = {"namespace": "private", "use": False}
        step({"return": {"struct": item}}, item, [item])
        invalid = [{"return": {"@struct": item}}, {"return": {"r#struct": item}}]
    yield messages + ["stop"], (0, False, answers)
    for action in invalid:
        bad = {"perform": {"action": action, "thorough": True, "within": 5000}}
        yield messages + [bad, "stop"], (1, True, answers)


def exercise(name, file):
    for build in (hosts.build, reference):
        with TemporaryDirectory() as temp:
            d = Path(temp)
            commands = build(d, file, here / name if build == hosts.build else name)
            for command in commands:
                for messages, expected in exchanges(name, file):
                    actual = run(d, command, messages)
                    if actual != expected:
                        raise ValueError(f"{name} {command}: {actual} vs {expected}")
    print(f"{name}: both compilers, four drivers, {len(list(exchanges(name, file)))} exchanges per driver")


def variants(original):
    both = {"csharp", "rust"}
    for method, rejected in [
        ("serve", {"csharp"}), ("driver", {"csharp"}), ("fingerprint", {"csharp"}),
        ("cancellation", {"csharp"}), ("bindAction", {"csharp"}), ("announce", {"csharp"}),
        ("codec", set()), ("limit", {"rust"}), ("announced", {"rust"}),
        ("self_", both), ("async", both), ("end-point", both), ("9lives", both), ("_", both),
    ]:
        file = deepcopy(original)
        file["actions"][0]["name"] = method
        yield "method " + method, file, rejected
        if method in ("announce", "announced"):
            file["announced"] = None
            yield "silent " + method, file, set()
    for word, rejected in [
        ("Driver", both), ("Codec", {"csharp"}), ("var", {"csharp"}), ("class", set()), ("record", set()),
        ("file", set()), ("bad.name", both), ("@class", both), ("r#type", both),
    ]:
        file = deepcopy(original)
        file["types"][word] = {"record": []}
        yield "type " + word, file, rejected
    file = deepcopy(original)
    file["types"].update({"Self": {"record": []}, "Self_": {"record": []}})
    yield "type suffix", file, {"rust"}
    file = deepcopy(original)
    words = sorted(CSHARP_KEYWORDS | RUST_KEYWORDS | {"self", "super", "crate", "i32", "u32", "str",
                                                     "String", "Option", "Vec", "Box", "record", "file",
                                                     "required", "scoped", "thorough", "world"})
    file["types"].update({word: {"record": []} for word in words})
    file["actions"][0]["inputs"] = [{"name": word, "type": "bool"} for word in words if word.islower()]
    yield "keyword and library names", file, set()
    for field in ("entry", "clone", "equalityContract", "deconstruct"):
        file = deepcopy(original)
        file["types"]["Entry"]["record"][0]["name"] = field
        yield "property " + field, file, {"csharp"}
    file = deepcopy(original)
    file["types"]["Scope"]["choice"][1]["fields"][0]["name"] = "module"
    yield "case property", file, {"csharp"}
    file = deepcopy(original)
    file["types"]["Scope"]["choice"].extend([{"name": tag, "fields": []} for tag in ("scope", "scopeCase")])
    yield "case suffix", file, {"csharp"}
    for inputs, rejected in [
        (["self", "self_"], {"rust"}), (["ref", "ref"], both), (["a-b"], both),
        (["readID", "read_id"], {"rust"}), (["__arglist", "async"], set()),
    ]:
        file = deepcopy(original)
        file["actions"][0]["inputs"] = [{"name": word, "type": "bool"} for word in inputs]
        yield f"inputs {inputs}", file, rejected


def matrix(original, cases=variants):
    with TemporaryDirectory() as temp:
        d = Path(temp)
        path = d / "sample.rulebook.json"
        path.write_text(json.dumps(original))
        csharp(d)
        rust(d)
        count = 0
        for label, file, rejected in cases(original):
            path.write_text(json.dumps(file))
            for target, command in [("csharp", ["dotnet", "build", "--no-restore", "-v:q"]),
                                    ("rust", ["cargo", "check", "--offline", "--lib"])]:
                try:
                    list(methods(file, target))
                    list(declarations(file, target))
                    invalid = False
                except ValueError:
                    invalid = True
                if invalid != (target in rejected):
                    raise ValueError(f"{label} {target}: unexpected independent decision")
                p = subprocess.run(command, cwd=d, capture_output=True, encoding="utf8", timeout=90)
                diagnostic = "REGLUR001" if target == "csharp" else "error: rulebook!"
                if bool(p.returncode) != invalid or invalid and diagnostic not in p.stdout + p.stderr:
                    raise ValueError(f"{label} {target}: expected rejection={invalid}\n{p.stdout}{p.stderr}")
                count += 1
        print(f"{count} generator decisions matched, including diagnostic origin")


if __name__ == "__main__":
    books = dict(published())
    check_spelling()
    for name, file in books.items():
        exercise(name, file)
    matrix(books["Indexing"])
