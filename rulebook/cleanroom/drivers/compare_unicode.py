"""Unicode spelling, source names, generator diagnostics and actual wire keys."""
from copy import deepcopy
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory

from compare import csharp, root, rust
from compare_generic import paths, run_lean
from compare_names import matrix
from compare_recursive import compare, published
from compare_types import contract
from methods import identifier, methods, spelling, type_name


words = [
    "skráFerð", "áfangastaður", "þakkaÞér", "ΣΟΣ", "ÖPNVÄnderung", "γραμμήID", "港", "船ID",
    "ßeta", "ﬃle", "ıd", "İzmir", "a٣B", "aⅢTo", "Δ_κόσμος", "𐐨ID", "𐐀", "가", "가", "각", "각",
    "é", "e\u0301", "x\u0301", "x\u0301\u0323", "x\u0323\u0301", "á\u0323", "नाव", "Δ\u0345",
    "Kelp", "Å", "Å", "x₁", "x²", "٣first", "a·b", "x\u200dy", "x\u200by", "🚢", "a_港",
    "A_ᅡ", "ᄀ_ᅡ", "i\u0307", "ᾀ", "x\u0305\u0301", "α\u0305\u0301", "a\u0327\u0301",
]


def expected(target, role, name):
    try:
        if role == "typeName":
            return type_name(name, target)
        if role == "input" and target == "csharp":
            return identifier(name, target)
        return spelling(name, target, variant=role == "variant")
    except ValueError:
        return None


def check_rule():
    cases = [(t, r, w) for t in ("csharp", "rust") for r in ("method", "input", "field", "variant", "typeName")
             for w in words]
    tests = [f'check ⟨.{t}, .{r}, "{w}"⟩' for t, r, w in cases]
    source = """import ReglurSpec.Vocabulary
open Lean ReglurSpec.Protocol.Vocabulary
def check (input : NativeName) : Option String :=
  if validName input then some (identifier input.target input.role input.original) else none
set_option maxRecDepth 8192
set_option maxHeartbeats 0
#eval IO.println (toJson #[""" + ",\n".join(tests) + "]).compress\n"
    p = run_lean(source, os.pathsep.join(map(str, [paths[0], root / "rulebook/.lake/build/lib/lean"])))
    if p.returncode:
        raise ValueError(p.stdout + p.stderr)
    for case, got in zip(cases, json.loads(p.stdout), strict=True):
        if got != expected(*case):
            raise ValueError(f"{case!r}: rule {got!r} vs independent {expected(*case)!r}")
    print(f"Published Unicode rule matched {len(cases)} independent spellings or rejections")


def check_source(source):
    results = [contract("Harbour", source, path=p) for p in paths]
    file, samples = results[0]
    keys = [field["name"] for field in file["types"]["Ferð"]["record"]]
    if results[0] != results[1] or keys != ["áfangastaður", "fjöldi", "γραμμήID", "港"]:
        raise ValueError(results)
    # Even target-invalid names are Lean data. Compare actual action encodings.
    for name in ("港", "γραμμήID", "e\u0301", "𐐨ID", "x₁"):
        changed = source.replace("skráFerð", f"«{name}»").replace("item", f"«{name}»")
        changed = changed.replace("end Harbour", f"""
#eval IO.println (Lean.toJson (rulebook.vocabulary.get!, Action.«{name}» samples.head!)).compress
end Harbour""")
        for path in paths:
            p = run_lean(changed, path)
            if p.returncode:
                raise ValueError(p.stdout + p.stderr)
            text, action = json.loads(p.stdout)
            [step] = json.loads(text)["actions"]
            if step["name"] != name or step["inputs"][0]["name"] != name or action != {name: {name: samples[0]}}:
                raise ValueError(f"{path}: {step} vs {action}")
    print("Both Lean compilers preserved Harbour and five quoted action/input pairs")
    return file, samples


def check_requests(source):
    preamble = source.split("@[action]")[0]
    for request in ("Þing", "İD", "Kelp", "𐐀ID"):
        short = request[0].lower() + request[1:]
        text = preamble + f"""
@[action "Skrá {{港}}"]
structure «{request}» where
  «港» : String
deriving DecidableEq, Repr, Inhabited

@[handler]
def Model.submit (m : Model) (r : «{request}») : Reglur.Outcome Model String String :=
  ⟨r.«港», [], m⟩

declare_actions
declare_rulebook "Harbour"
#eval IO.println (Lean.toJson (rulebook.vocabulary.get!, rulebook.catalog, Action.«{short}» "Höfn")).compress
end Harbour
"""
        for path in paths:
            p = run_lean(text, path)
            if p.returncode:
                raise ValueError(p.stdout + p.stderr)
            vocabulary, (catalog, action) = json.loads(p.stdout)
            [step] = json.loads(vocabulary)["actions"]
            [entry] = [e for e in json.loads(catalog) if e["kind"] == "action"]
            if (step["name"] != short or entry["title"] != short or entry["inputs"] != ["港"] or
                    entry["template"] != "Skrá {港}" or action != {short: {"港": "Höfn"}}):
                raise ValueError(f"{request}: {entry}, {step}, {action}")
    print("Both compilers matched four request names, title templates, catalog inputs and action encodings")


def variants(original):
    both = {"csharp", "rust"}
    for word in ("e\u0301", "x\u0301", "x\u0301\u0323", "x\u0323\u0301", "Kelp", "가", "각", "x²", "x₁",
                 "x\u200dy", "🚢", "𐐨ID", "٣first", "ᄀ_ᅡ", "नाव"):
        rejected = {t for t in both if expected(t, "method", word) is None}
        yield repr(word), {**original, "actions": [{**original["actions"][0], "name": word}]}, rejected
    for a, b, rejected in [("Þing", "þing", both), ("ßeta", "sSeta", {"csharp"}),
                           ("ΣΟΣ", "σοσ", {"rust"}), ("İ", "i\u0307", both),
                           ("ıd", "id", {"csharp"}), ("café", "cafe", set())]:
        for place in ("method", "field", "variant", "input"):
            file = deepcopy(original)
            want = rejected
            if place == "method":
                file["actions"] = [{"name": n, "inputs": []} for n in (a, b)]
            elif place == "variant":
                file["types"]["Átt"]["choice"] = [{"name": n, "fields": []} for n in (a, b)]
                want = both if "csharp" in rejected else set()
            else:
                fields = [{"name": n, "type": "nat"} for n in (a, b)]
                if place == "field":
                    file["types"]["Ferð"]["record"] = fields
                else:
                    file["actions"][0]["inputs"] = fields
            if place == "input":
                want = {"rust"} if spelling(a, "rust") == spelling(b, "rust") else set()
            yield (a, b, place), file, want


def check_native(file):
    names = ["ßeta", "ﬃle", "ıd", "İzmir", "ΣΟΣ", "ÖPNVÄnderung", "a٣B", "船ID", "港"]
    data = {**file, "actions": [{"name": n, "inputs": []} for n in names]}
    with TemporaryDirectory() as temp:
        d = Path(temp)
        (d / "sample.rulebook.json").write_text(json.dumps(data, ensure_ascii=False), encoding="utf8")
        for target, build in [("csharp", csharp), ("rust", rust)]:
            want = list(methods(data, target))
            actual = build(d)
            if actual != want:
                raise ValueError(f"{target}: {actual} vs {want}")
    print(f"Both native generators matched {len(names)} method spellings each")


if __name__ == "__main__":
    check_rule()
    source = published(("unicodeName",))["Harbour"]
    file, samples = check_source(source)
    check_requests(source)
    item = samples[0]
    compare("Harbour", file, samples, [
        {**item, "áfangastaður": "Norður"},
        {("«港»" if k == "港" else k): v for k, v in item.items()},
        {("a\u0301fangastaður" if k == "áfangastaður" else k): v for k, v in item.items()},
    ])
    check_native(file)
    matrix(file, variants)
