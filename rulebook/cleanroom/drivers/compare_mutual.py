"""Compile the published mutual declarations and check both generated driver targets."""
from copy import deepcopy
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from compare import csharp, root, rust
from compare_generic import paths, run_lean
from compare_recursive import compare, compare_layout, published
from compare_types import contract
from declarations import declarations
from journeys import itinerary, routes, samples


def both(name, text, expected):
    results = [contract(name, text, path=p) for p in paths]
    if results[0] != results[1] or results[0][1] != expected:
        raise ValueError((results, expected))
    return results[0][0]


def check_journeys(source):
    file = both("Journeys", source, samples)
    if file["types"] != routes("String"):
        raise ValueError(file)
    supplied = source.replace("structure Model", """instance : Lean.ToJson (Leg String) :=
  ⟨fun _ => .str "marker"⟩
structure Model""")
    if both("Journeys", supplied, samples[:2] + [{"travel": {"leg": "marker"}}]) != file:
        raise ValueError("the supplied encoder changed the vocabulary")
    two = source.replace("(Route String) (Route String)", "(Route String) (Route Nat)").replace(
        "⟨item, [item], m⟩", "⟨item, [], m⟩")
    two += """
#guard Lean.toJson (Journeys.Route.travel (.via 2 .finish) : Journeys.Route Nat) ==
  (Lean.Json.parse r#"{"travel":{"leg":{"via":{"next":"finish","port":2}}}}"#).toOption.get!
"""
    if both("Journeys", two, samples)["types"] != {**routes("String"), **routes("Nat")}:
        raise ValueError("concrete cycles were not kept separate")
    print("Both compilers matched direct and mutual recursion, two specializations and a supplied leg encoder")
    return file


def check_loop(source):
    for text, reason in [(source, "no finite value"),
                         (source.replace("next : Route", "next : Option (Option Route)"), "adjacent options"),
                         (source.replace("next : Route", "next : Nat → Route"), "function is not driver data")]:
        for path in paths:
            p = run_lean(text, path)
            if not p.returncode or reason not in p.stdout:
                raise ValueError(f"{path}: expected {reason}: {p.stdout} {p.stderr}")

    def example(text, value, ty="Route"):
        return text.replace("end Loop", f"def samples : List ({ty}) := [{value}]\nend Loop")

    def via(port, rest):
        return {"travel": {"leg": {"via": {"port": port, "next": rest}}}}

    optional = both("Loop", example(source.replace("next : Route", "next : Option Route"),
                                     '.travel (.via "Hull" none)'), [via("Hull", None)])
    listed = both("Loop", example(source.replace("next : Route", "next : List Route"),
                                   '.travel (.via "Hull" [.travel (.via "Riga" [])])'),
                  [via("Hull", [via("Riga", [])])])
    record = source.replace("inductive Leg where\n    | via (port : String) (next : Route)",
                            "structure Leg where\n    port : String\n    next : Option Route")
    mixed = both("Loop", example(record, '.travel ⟨"Hull", none⟩'),
                 [{"travel": {"leg": {"port": "Hull", "next": None}}}])
    if "record" not in mixed["types"]["Leg"]:
        raise ValueError("the record became a tagged choice")
    finite = source.replace("| travel", "| stop\n    | travel")
    hidden = finite.replace("  inductive Leg", """  inductive Other where
    | hidden (x : Nat → Nat)
  inductive Leg""")
    if set(both("Loop", example(hidden, ".stop"), ["stop"])["types"]) != {"Route", "Leg"}:
        raise ValueError("an unreachable sibling entered the vocabulary")
    higher = finite.replace("Route where", "Route (F : Type → Type) where").replace(
        "Leg where", "Leg (F : Type → Type) where").replace("leg : Leg", "leg : Leg F").replace(
        "next : Route", "next : Route F").replace("port : String", "port : F String").replace(
        "Nat Route :=", "Nat (Route List) :=")
    both("Loop", example(higher, '.travel (.via ["Hull"] .stop)', "Route List"), [via(["Hull"], "stop")])
    print("Both compilers matched optional, list, record, unreachable and higher-order members and three rejections")
    return optional, listed, mixed


def check_endless(optional, endless):
    with TemporaryDirectory() as temp:
        directory = Path(temp)
        path = directory / "sample.rulebook.json"
        path.write_text(json.dumps(optional))
        csharp(directory)
        rust(directory)
        path.write_text(json.dumps(endless))
        for target, command in [("csharp", ["dotnet", "build", "--no-restore", "-v:q"]),
                                ("rust", ["cargo", "check", "--offline", "--lib"])]:
            try:
                list(declarations(endless, target))
            except ValueError as error:
                if "no finite value" not in str(error):
                    raise
            else:
                raise ValueError(f"{target} reader accepted {endless['rulebook']}")
            p = subprocess.run(command, cwd=directory, capture_output=True, encoding="utf8", timeout=90)
            if not p.returncode or "no finite value" not in p.stdout + p.stderr:
                raise ValueError(p.stdout + p.stderr)
    print(f"Both native generators and readers accepted optional termination and rejected {endless['rulebook']}")


def check_rule():
    source = """import ReglurSpec.Vocabulary
open ReglurSpec.Protocol.Vocabulary
def graph : TypeReferences := ⟨["Route"], [("Leg","Route"),("Route","Route"),("Route","Leg"),("Other","Other")]⟩
example : mutualTypes graph ["Leg","Route"] := by unfold mutualTypes; decide
example : ¬ mutualTypes graph ["Route"] := by unfold mutualTypes; decide
example : ¬ mutualTypes graph ["Route","Leg","Other"] := by unfold mutualTypes; decide
example : ¬ mutualTypes graph ["Route","Route"] := by unfold mutualTypes; decide
"""
    p = run_lean(source, os.pathsep.join(map(str, [paths[0], root / "rulebook/.lake/build/lib/lean"])))
    if p.returncode:
        raise ValueError(p.stdout + p.stderr)
    print("Published reachability rule checked complete, missing, unrelated and duplicate definitions")


if __name__ == "__main__":
    sources = published(("mutualTypes",))
    check_rule()
    file = check_journeys(sources["Journeys"])
    optional, listed, mixed = check_loop(sources["Loop"])
    compare_layout([file, optional, listed, mixed])
    compare("Journeys", file, samples + [itinerary(*map(str, range(20)))],
            [{"travel": {"leg": "finish"}}, {"pause": {"rest": {"travel": {}}}}, itinerary(2)])
    endless = deepcopy(optional)
    field = endless["types"]["Leg"]["choice"][0]["fields"][1]
    field["type"] = field["type"]["option"]
    check_endless(optional, endless)
