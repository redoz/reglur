"""Complete type constructors in Lean and check the resulting ordinary driver vocabulary."""
from copy import deepcopy
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from compare import csharp, root, rust
from compare_generic import paths, run_lean
from compare_recursive import compare, published
from compare_types import contract
from declarations import declarations
from generic import station


def check_rule():
    source = """import ReglurSpec.Vocabulary
open ReglurSpec.Protocol.Vocabulary
def sensor : ConstructorArgument := ⟨⟨"Tagged", ["String"]⟩, 1, ["Bool"]⟩
example : completeConstructor sensor ⟨"Tagged", ["String", "Bool"]⟩ := by
  unfold completeConstructor; decide
example : ¬ completeConstructor sensor ⟨"Tagged", ["Bool", "String"]⟩ := by
  unfold completeConstructor; decide
example : ¬ completeConstructor {sensor with supplied := []} ⟨"Tagged", ["String"]⟩ := by
  unfold completeConstructor; decide
example : ¬ completeConstructor {sensor with remaining := 2} ⟨"Tagged", ["String", "Bool"]⟩ := by
  unfold completeConstructor; decide
"""
    result = run_lean(source, os.pathsep.join(map(str, [paths[0], root / "rulebook/.lake/build/lib/lean"])))
    if result.returncode:
        raise ValueError(result.stdout + result.stderr)
    print("Published construction rule checked argument order and arity")


def accepted(source):
    results = [contract("Readings", source, path=p) for p in paths]
    file, samples = results[0]
    expected = [{"history": {"readings": history}, "latest": {"readings": latest},
                 "sensor": {"readings": {"key": key, "value": flag}}}
                for history, latest, key, flag in [([], None, "north", False), ([1, 0], 0, "south", True)]]
    if results[0] != results[1] or file["types"] != station() or samples != expected:
        raise ValueError(results)
    alias = source.replace("structure Station", "abbrev Many := List\nstructure Station").replace(
        "Series List Nat", "Series Many Nat")
    for path in paths:
        if contract("Readings", alias, path=path) != results[0]:
            raise ValueError("alias changed the vocabulary or the samples")
    print("Both compilers matched five predicted definitions, samples and alias expansion")
    return file, samples


def variations(source):
    anonymous = "(fun α => List (Option α))"
    base = source.replace(anonymous, "List")
    declaration = "structure Result (F : Type → Type) where\n  value : F Nat"
    recursive = base.replace(declaration, """inductive Result (F : Type → Type) where
  | stop
  | next (value : F Nat) (rest : List (Result F))""")
    wrapper = base.replace(declaration, """structure Series (F : Type → Type) (α : Type) where
  readings : F α
structure Outer (α : Type) where
  payload : Series List α""").replace("Result List", "Outer Nat")
    binary = base.replace(declaration, """structure Pair (α β : Type) where
  first : α
  second : β
structure Result (F : Type → Type → Type) where
  value : F Nat String""").replace("Result List", "Result Pair")
    for text, value, expected in [
        (recursive, "Result.next [2] [.stop]", {"next": {"value": [2], "rest": ["stop"]}}),
        (wrapper, "(⟨⟨[3]⟩⟩ : Outer Nat)", {"payload": {"readings": [3]}}),
        (binary, "(⟨⟨1, \"a\"⟩⟩ : Result Pair)", {"value": {"first": 1, "second": "a"}}),
        (base.replace("Result List", "Result Array"), "(⟨#[4]⟩ : Result Array)", {"value": [4]}),
    ]:
        text = text.replace("end Transform", f"def samples := [{value}]\nend Transform")
        results = [contract("Transform", text, path=p) for p in paths]
        if results[0] != results[1] or results[0][1] != [expected]:
            raise ValueError(results)
    alias = source.replace(anonymous, "Many").replace(
        "structure Model", "abbrev Many (α : Type) := List (Option α)\nstructure Model")
    indexed = base.replace("structure Model", "inductive Indexed : Type → Type where\n  | n : Indexed Nat\nstructure Model")
    for text, reason in [
        (source, "named type constructor"),
        (alias, "named type constructor"),
        (indexed.replace("Result List", "Result Indexed"), "unindexed type constructor"),
        (base.replace("F Nat", "Nat → F Nat"), "function is not driver data"),
        (base.replace("Result List", "Result Option").replace("F Nat", "F (Option Nat)"), "adjacent options"),
        (base.replace("F Nat", "F 2").replace("Type → Type", "Nat → Type")
         .replace("structure Model", "structure Sized (n : Nat) where\n  data : Nat\nstructure Model")
         .replace("Result List", "Result Sized"), "taking types"),
    ]:
        for path in paths:
            p = run_lean(text, path)
            line = text.split("declare_rulebook")[0].count("\n") + 1
            if not p.returncode or f":{line}:0: error:" not in p.stdout or reason not in p.stdout:
                raise ValueError(f"{path}: expected {reason}: {p.stdout} {p.stderr}")
    print("Both compilers matched four further encodings and six assembly rejections")


def malformed(file):
    with TemporaryDirectory() as temp:
        d = Path(temp)
        path = d / "sample.rulebook.json"
        path.write_text(json.dumps(file))
        csharp(d)
        rust(d)
        for shape, reasons in [
            ({"ref": "TaggedOfString"}, ("TaggedOfString", "TaggedOfString")),
            ({"apply": "List"}, ("does not know", "not a type this macro supports")),
            ({"option": {"option": "nat"}}, ("adjacent options", "adjacent options")),
        ]:
            bad = deepcopy(file)
            bad["types"]["SeriesOfTaggedOfStringBool"]["record"][0]["type"] = shape
            path.write_text(json.dumps(bad))
            for target, reason, command in [
                ("csharp", reasons[0], ["dotnet", "build", "--no-restore", "-v:q"]),
                ("rust", reasons[1], ["cargo", "check", "--offline", "--lib"]),
            ]:
                try:
                    list(declarations(bad, target))
                except ValueError:
                    pass
                else:
                    raise ValueError(f"{target} reader accepted {shape}")
                p = subprocess.run(command, cwd=d, capture_output=True, encoding="utf8", timeout=90)
                if not p.returncode or reason not in p.stdout + p.stderr:
                    raise ValueError(f"{target} {shape}: {p.stdout} {p.stderr}")
    print("Both native generators and readers rejected all three malformed vocabularies")


if __name__ == "__main__":
    sources = published(("completeConstructor",))
    check_rule()
    file, samples = accepted(sources["Readings"])
    variations(sources["Transform"])
    first = samples[0]
    compare("Readings", file, samples, [{**first, "latest": {}}, {**first, "history": {"readings": 1}},
                                        {**first, "sensor": {"readings": {"key": "west"}}}])
    malformed(file)
