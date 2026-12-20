"""Compare nested recursive types from the reading edition with their concrete field graphs."""
from copy import deepcopy
import os

from compare import root
from compare_generic import paths, run_lean
from compare_mutual import both, check_endless
from compare_recursive import compare, compare_layout, published
from folders import folder, folders, link, redirects, samples


def check_folders(text):
    file = both("Folders", text, samples)
    if file["types"] != folders():
        raise ValueError(file)
    provided = text.replace("inductive Entry", """instance [Lean.ToJson α] : Lean.ToJson (Contents α) :=
  ⟨fun _ => .str "marker"⟩
inductive Entry""")
    marked = {"folder": {"items": "marker"}}
    if both("Folders", provided, [marked, link(), marked]) != file:
        raise ValueError("the conditional encoder changed the vocabulary")
    array = text.replace("List α", "Array α").replace("⟨[", "⟨#[")
    if both("Folders", array, samples) != file:
        raise ValueError("arrays and lists with identical fields differ on the wire")
    print("Both compilers matched predicted nested records, arrays and conditional encoder precedence")
    return file


def check_redirects(text):
    adjacent = text.replace("target : α", "target : Option α").replace(
        "Destination Page", "Destination (Option Page)")
    for source, reason in [(text, "no finite value"), (adjacent, "adjacent options")]:
        for path in paths:
            p = run_lean(source, path)
            if not p.returncode or reason not in p.stdout:
                raise ValueError(f"{path}: expected {reason}: {p.stdout} {p.stderr}")

    def example(source, value):
        return source.replace("end Redirects", f"def samples : List Page := [{value}]\nend Redirects")

    optional = both("Redirects", example(text.replace("target : α", "target : Option α"),
                                         ".redirect ⟨none⟩"),
                    [{"redirect": {"destination": {"target": None}}}])
    twice = text.replace("| redirect", "| stop\n  | redirect").replace(
        "Destination Page", "Destination (Destination Page)")
    nested = both("Redirects", example(twice, ".redirect ⟨⟨.stop⟩⟩"),
                  [{"redirect": {"destination": {"target": {"target": "stop"}}}}])
    if set(nested["types"]) != {"Page", "DestinationOfPage", "DestinationOfDestinationOfPage"}:
        raise ValueError(nested)
    choice = text.replace("structure Destination (α : Type) where\n  target : α",
                          "inductive Destination (α : Type) where\n  | absent\n  | present (target : α)")
    tagged = both("Redirects", example(choice, ".redirect (.present (.redirect .absent))"),
                  [{"redirect": {"destination": {"present": {"target": {"redirect": {"destination": "absent"}}}}}}])
    phantom = text.replace("target : α", "code : Nat")
    unused = both("Redirects", example(phantom, ".redirect ⟨3⟩"),
                  [{"redirect": {"destination": {"code": 3}}}])
    print("Both compilers matched optional, twice-wrapped, choice and phantom fields and two rejections")
    return optional, nested, tagged, unused


def check_rule():
    source = """import ReglurSpec.Vocabulary
open ReglurSpec.Protocol.Vocabulary
def fields := [("Entry","ContentsOfEntry"), ("ContentsOfEntry","Entry"),
               ("Entry","ShortcutOfEntry"), ("ShortcutOfEntry","Entry"), ("Index","Entry")]
example : recursiveGroup ⟨fields,"ContentsOfEntry","ShortcutOfEntry"⟩ true := by
  unfold recursiveGroup; decide
example : recursiveGroup ⟨fields,"Index","Entry"⟩ false := by unfold recursiveGroup; decide
"""
    p = run_lean(source, os.pathsep.join(map(str, [paths[0], root / "rulebook/.lake/build/lib/lean"])))
    if p.returncode:
        raise ValueError(p.stdout + p.stderr)
    print("Published grouping rule distinguished mutual reachability from one-way use")


if __name__ == "__main__":
    sources = published(("recursiveGroup",))
    check_rule()
    file = check_folders(sources["Folders"])
    optional, nested, tagged, unused = check_redirects(sources["Redirects"])
    compare_layout([file, optional, nested, tagged, unused])
    invalid = [{"folder": {"items": []}}, {"link": {"destination": {}}}, folder(link("missing"))]
    compare("Folders", file, samples, invalid)
    # Also exercise native request decoding by making the same type an input.
    echo = deepcopy(file)
    echo["actions"][0]["inputs"][0]["type"] = file["returned"]
    compare("FolderEcho", echo, samples + [link(folder(link(folder())))], invalid)
    check_endless(optional, {**optional, "types": redirects()})
