"""Use the published examples as inputs to both compilers and both pairs of codecs."""
from copy import deepcopy
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

import codecgen
from compare_types import contract, drivers, exercise, here, independent, lean, root
from declarations import declarations, recursive_edges


def published(rules=("recursiveLayout", "optionalItem")):
    html = (root / "rulebook/reglur.html").read_text(encoding="utf8")
    catalog = json.loads(html.split('id="book">')[1].split("</script>")[0])["catalog"]
    sources = {}
    for rule in rules:
        [entry] = [e for e in catalog if e["id"] == "ReglurSpec.Protocol.Vocabulary." + rule]
        for language, text in re.findall(r"```(\w+)\n(.*?)\n```", entry["description"], re.S):
            if language == "lean":
                name = re.search(r"^namespace (\w+)", text, re.M)[1]
                sources[name] = text
            extension = {"lean": "lean", "csharp": "cs", "rust": "rs"}[language]
            if text != (here / f"{name}.{extension}").read_text(encoding="utf8").strip():
                raise ValueError(f"republish {name}.{extension}")
    return sources


def invalid_options(directory, original):
    pair = {"option": {"option": "nat"}}
    for place in ("field", "input", "returned", "announced"):
        file = deepcopy(original)
        if place == "field":
            file["types"]["Plot"]["record"][0]["type"] = {"list": pair}
        elif place == "input":
            file["actions"][0]["inputs"][0]["type"] = pair
        else:
            file[place] = pair
        (directory / "sample.rulebook.json").write_text(json.dumps(file))
        for target, command in [("csharp", ["dotnet", "build", "--no-restore", "-v:q"]),
                                ("rust", ["cargo", "check", "--offline", "--lib"])]:
            try:
                list(declarations(file, target))
            except ValueError as error:
                if "adjacent options" not in str(error):
                    raise
            else:
                raise ValueError(f"{target} reader accepted adjacent options at {place}")
            p = subprocess.run(command, cwd=directory, encoding="utf8", capture_output=True, timeout=90)
            if not p.returncode or "adjacent options" not in p.stderr + p.stdout:
                raise ValueError(f"{target} failed to diagnose {place}: {p.stderr} {p.stdout}")
    print("Both generators and independent readers rejected adjacent options at four positions")


def compare_layout(files):
    """Check the rulebook's executable decision against the independent layout graph."""
    examples = []
    expected = []
    for file in files:
        types = file["types"]
        boxed = set(recursive_edges(types))
        for owner, definition in types.items():
            groups = [definition["record"]] if "record" in definition else [
                case["fields"] for case in definition["choice"]]
            for fields in groups:
                for field in fields:
                    ty = field["type"]
                    examples.append([types, owner, ty])
                    child = ty.get("option", ty) if isinstance(ty, dict) else ty
                    target = child.get("ref") if isinstance(child, dict) else None
                    expected.append((owner, target) in boxed)
    source = f'''import ReglurSpec.Vocabulary
open Lean ReglurSpec.Protocol.Vocabulary
#eval IO.println (toJson ((Json.parse r#"{json.dumps(examples)}"#).toOption.get!.getArr?.toOption.get!.map fun x =>
  let parts := x.getArr?.toOption.get!
  needsBox ⟨.rust, parts[1]!.getStr?.toOption.get!, parts[2]!, parts[0]!⟩)).compress
'''
    paths = [root / ".lake/build/lib/lean", root / "rulebook/.lake/build/lib/lean"]
    result = subprocess.run([lean, "--stdin"], cwd=here, input=source, encoding="utf8",
                            env=dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths))),
                            capture_output=True, timeout=60)
    if result.returncode or json.loads(result.stdout) != expected:
        raise ValueError(f"Layout disagreement: {result.stdout} {result.stderr} vs {expected}")
    print(f"Published layout rule matched all {len(expected)} field decisions")


def compare(name, file, samples, invalid):
    indexed = file["actions"][0]["inputs"][0]["type"] == "nat"
    consumer = (here / f"{name}.cs").is_file() and (here / f"{name}.rs").is_file()
    if consumer:
        with TemporaryDirectory() as temp:
            independent(Path(temp), name, file)
    with TemporaryDirectory() as temp:
        for cmd in codecgen.build(Path(temp), file):
            data = "".join(json.dumps(item) + "\n" for item in samples + invalid)
            p = subprocess.run(cmd, input=data, encoding="utf8", cwd=temp, capture_output=True,
                               check=True, timeout=30)
            values = [json.loads(line) if line != "invalid" else line for line in p.stdout.splitlines()]
            if values != samples + ["invalid"] * len(invalid):
                raise ValueError(f"{name} independent round trip: {values}")
    with TemporaryDirectory() as temp:
        directory = Path(temp)
        for cmd in drivers(directory, name, file, echo=not consumer):
            exercise(directory, cmd, file, samples, [-1, None] if indexed else invalid,
                     inputs=range(len(samples)) if indexed else None)
        if name == "Survey":
            invalid_options(directory, file)
    print(f"{name}: {len(samples)} values, {len(invalid)} codec rejections and "
          f"{2 if indexed else len(invalid)} driver rejections per target")


def cutting(parent, year=2025):
    return {"cutting": {"parent": parent, "year": year}}


def mutual(original):
    # A second path to Plant through a list must not affect its inline layout.
    file = deepcopy(original)
    file["types"]["Plant"]["choice"][1]["fields"][0]["type"] = {"ref": "Graft"}
    file["types"]["Graft"] = {"record": [
        {"name": "origin", "type": {"option": {"ref": "Plant"}}},
        {"name": "nearby", "type": {"list": {"ref": "Plant"}}}]}
    return file


if __name__ == "__main__":
    sources = published()
    paths = [root / ".lake/build/lib/lean", root / "rulebook/independent/.lake/build/lib/lean"]
    for path in paths:
        try:
            contract("Amendment", sources["Amendment"] + "\ndef Amendment.samples := [0]", path=path)
        except ValueError as error:
            if "adjacent options" not in str(error):
                raise
        else:
            raise ValueError(f"{path} accepted Amendment")
    print("Both Lean compilers rejected Amendment")
    books = {}
    for name in ("Orchard", "Nursery", "Survey"):
        a, b = [contract(name, sources[name], path=path) for path in paths]
        if a != b:
            raise ValueError(f"{name}: compilers disagree on vocabulary or JSON: {a} vs {b}")
        books[name] = a
    print("Both Lean compilers matched on all three vocabularies and sample encodings")
    orchard, plants = books["Orchard"]
    deep = "seed"
    for i in range(50):
        deep = cutting(deep, i)
    compare("Orchard", orchard, plants + [deep], [cutting(None), cutting({"cutting": {"year": 1}}),
                                                cutting(cutting("unknown")), cutting("seed", -1)])
    compare("Nursery", *books["Nursery"], [{"fork": {"branches": "nil", "tip": None}},
                                           {"fork": {"branches": [], "tip": "none"}}])
    compare("Survey", *books["Survey"], [{"readings": 0, "notes": []}, {"notes": []},
                                         {"readings": [], "notes": [[False]]}])
    first = cutting({"origin": None, "nearby": []})
    graft = mutual(orchard)
    compare("GraftExample", graft, [first, cutting({"origin": first, "nearby": ["seed", first]})],
            [cutting("seed"), cutting({"origin": "seed", "nearby": [None]})])
    link = deepcopy(orchard)
    ref = {"ref": "Link"}
    link["actions"][0]["inputs"][0]["type"] = link["returned"] = link["announced"] = ref
    link["types"] = {"Link": {"record": [{"name": "next", "type": {"option": ref}}]}}
    compare("Link", link, [{"next": None}, {"next": {"next": None}}], [{}, {"next": {"next": 0}}])
    compare_layout([file for file, _ in books.values()] + [graft, link])
