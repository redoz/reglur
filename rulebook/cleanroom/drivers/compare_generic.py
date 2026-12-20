"""Compare generic specialization and the existence of finite wire values."""
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from compare import csharp, here, lean, root, rust
from compare_recursive import compare, published
from compare_types import contract
from declarations import declarations
from generic import label, routes

paths = [root / ".lake/build/lib/lean", root / "rulebook/independent/.lake/build/lib/lean"]


def run_lean(source, path):
    return subprocess.run([lean, "--stdin"], cwd=here, input=source, encoding="utf8",
                          env=dict(os.environ, LEAN_PATH=str(path)), capture_output=True, timeout=30)


def check_sources(sources):
    source = sources["Routes"]
    for a, b, text in [
        ("Nat", ("Option", "String"), source),
        ("Nat", "Nat", source.replace("(Option String)", "Nat").replace("none", "4").replace('(some "port")', "5")),
        (("List", "Nat"), ("Array", "Nat"), source.split("def samples")[0].replace(
            "Nat (Option String)", "(List Nat) (Array Nat)") +
         "def samples : List (Plan (List Nat) (Array Nat)) := [⟨.via [1] .stop, .via #[2] .stop, .stop⟩]\nend Routes"),
        ("Nat", ("Option", "String"), source.replace("structure Model", "abbrev Point := Nat\nstructure Model")
         .replace("Plan Nat", "Plan Point")),
    ]:
        expected = routes(a, b)
        results = [contract("Routes", text, path=p) for p in paths]
        file, samples = results[0]
        if results[0] != results[1] or file["types"] != expected or file["returned"] != {"ref": label(("Plan", a, b))}:
            raise ValueError(f"specialization mismatch: {results} vs {expected}")
        if text == source:
            original = file, samples
    print("Both compilers matched four specialization predictions, complete vocabularies and sample encodings")
    collision = source.split("def samples")[0].replace(
        "structure Plan", "structure PathOfNat where\n  count : Nat\nderiving Repr, DecidableEq, Inhabited\n\nstructure Plan"
    ).replace("alternative : Path α", "alternative : PathOfNat") + "end Routes"
    endless = sources["Endless"]
    sized = endless.replace("structure Model", "structure Sized (n : Nat) where\n  x : Nat\nstructure Model")
    empty = endless.replace("structure Model", """inductive Void where
structure Parcel (α : Type) where
  item : α
  extra : Option Void
structure Model""").replace("Chain String", "Parcel String")
    for text, reason in [(endless, "no finite value"), (sources["Tower"], "indexed driver type"),
                         (sized.replace("Chain String", "Sized 3"), "value parameters"),
                         (empty.replace("Option Void", "Void"), "no finite value"),
                         (empty, None), (collision, "two different types")]:
        for p in paths:
            result = run_lean(text, p)
            if bool(result.returncode) != bool(reason) or reason and reason not in result.stdout + result.stderr:
                raise ValueError(f"expected {reason} from {p}: {result.stdout} {result.stderr}")
    print("Both compilers matched on five rejections and the optional empty choice")
    return original


def graphs():
    a, b = {"ref": "A"}, {"ref": "B"}

    def fields(*types):
        return [{"name": f"part{i}", "type": t} for i, t in enumerate(types)]

    def choice(*groups):
        return {"choice": [{"name": f"case{i}", "fields": fields(*ts)} for i, ts in enumerate(groups)]}

    yield {"ChainOfString": {"choice": [{"name": "link", "fields": [
        {"name": "value", "type": "string"}, {"name": "next", "type": {"ref": "ChainOfString"}}]}]}}, False
    yield {"A": {"record": fields(a)}}, False
    yield {"A": choice([a], [b]), "B": choice([a])}, False
    yield {"A": choice([a], [b]), "B": {"record": []}}, True
    yield {"A": choice([a, b]), "B": {"record": []}}, False
    for edge in [a, {"list": a}, {"option": a}]:
        graph = {"A": {"record": fields(b)}, "B": choice([edge])}
        yield graph, edge != a
        yield dict(reversed(list(graph.items()))), edge != a
    yield {"A": choice([], [a])}, True
    yield {"A": choice(), "B": {"record": fields({"option": a})}}, True
    yield {"A": choice(), "B": {"record": fields(a)}}, False
    yield {"A": choice(), "B": choice([b], [a])}, False


def check_graphs(file):
    cases = list(graphs())
    data = json.dumps([types for types, _ in cases])
    source = f'''import ReglurSpec.Vocabulary
open Lean ReglurSpec.Protocol.Vocabulary
#eval IO.println (toJson ((Json.parse r#"{data}"#).toOption.get!.getArr?.toOption.get!.map constructible)).compress
'''
    p = run_lean(source, os.pathsep.join(map(str, [paths[0], root / "rulebook/.lake/build/lib/lean"])))
    if p.returncode or json.loads(p.stdout) != [ok for _, ok in cases]:
        raise ValueError(f"published finite-value decision: {p.stdout} {p.stderr}")
    with TemporaryDirectory() as temp:
        d = Path(temp)
        path = d / "sample.rulebook.json"
        path.write_text(json.dumps(file))
        csharp(d)
        rust(d)
        for types, ok in cases:
            candidate = {**file, "types": {**file["types"], **types}}
            path.write_text(json.dumps(candidate))
            for target, command in [("csharp", ["dotnet", "build", "--no-restore", "-v:q"]),
                                    ("rust", ["cargo", "check", "--offline", "--lib"])]:
                try:
                    list(declarations(candidate, target))
                except ValueError as error:
                    if ok or "no finite value" not in str(error):
                        raise
                else:
                    if not ok:
                        raise ValueError(f"{target} reader accepted {types}")
                p = subprocess.run(command, cwd=d, capture_output=True, encoding="utf8", timeout=90)
                if bool(p.returncode) == ok or not ok and "no finite value" not in p.stdout + p.stderr:
                    raise ValueError(f"{target} {types}: {p.stdout} {p.stderr}")
    print(f"Published rule, independent readers and both generators matched {len(cases)} type graphs")


if __name__ == "__main__":
    file, samples = check_sources(published(("specialization", "finiteValues")))
    second = samples[1]
    invalid = [{**second, "home": second["outward"]}, {**second, "outward": second["home"]},
               {**second, "alternative": {"via": {"point": 1}}}]
    compare("Routes", file, samples, invalid)
    parcel = {"ref": "ParcelOfString"}
    optional = {**file, "returned": parcel, "announced": parcel,
                "actions": [{"name": "send", "inputs": [{"name": "item", "type": parcel}]}],
                "types": {"Void": {"choice": []}, "ParcelOfString": {"record": [
                    {"name": "item", "type": "string"}, {"name": "extra", "type": {"option": {"ref": "Void"}}}]}}}
    compare("EmptyParcel", optional, [{"item": "book", "extra": None}],
            [{"item": "book", "extra": "something"}, {"item": "book"}])
    check_graphs(file)
