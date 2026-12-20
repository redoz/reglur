"""Compile Canopy selections on isolated Lean paths and compare canonical names and diagnostics."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from compare import compile_source, here, paths, root
from name_reading import predictions
import re

PRELUDE = """
namespace Canopy
namespace Swapped
@[invariant "Wrong role"] def yieldOf (x : Nat) : Prop := x = 0
@[rule "Wrong role"] def capacity (x y : Nat) : Prop := x = y
end Swapped
namespace Plain
abbrev yieldOf := Forest.yieldOf
abbrev capacity := Forest.capacity
end Plain
namespace Different
@[rule "Other input"] def yieldOf (x y : Bool) : Prop := x = y
@[invariant "Other view"] def capacity (x : Bool) : Prop := x = true
end Different
namespace Forward
export Forest (yieldOf capacity)
end Forward
namespace Again
export Forest (yieldOf capacity)
end Again
namespace Reserved
@[rule "Protected"] protected def yieldOf (x y : Nat) : Prop := x = y
@[invariant "Protected"] protected def capacity (x : Nat) : Prop := x = 1
end Reserved
namespace Forest.Branch
export Canopy.Orchard (yieldOf capacity)
end Forest.Branch
namespace Both
export Forest (yieldOf capacity)
export Orchard (yieldOf capacity)
end Both
opaque rain : Nat → Prop
@[rule "Uncertain"] def uncertain (x y : Nat) : Prop := rain (x+y)
@[invariant "Unknown"] def uncertainLaw (x : Nat) : Prop := rain x
#guard harvest.requirements.map (·.name) == [`Canopy.Forest.yieldOf,`Canopy.Orchard.yieldOf]
#guard limits.map (·.source) == [some `Canopy.Orchard.capacity,some `Canopy.Forest.capacity]
#guard harvest.requirements.map (fun r => r.permits 8 4) == [false,true]
#guard limits.map (·.title) == ["rainfall: Collect at most five","rainfall: Collect at most ten"]
"""


def cases(n, other, undecided):
    both = "open Forest Orchard"
    renamed = f"open Forest renaming {n} → crop"
    return {
        "one open": ("open Forest", n),
        "two opens": (both, n),
        "reversed": ("open Orchard Forest", n),
        "qualified": (both, "Orchard."+n),
        "absolute": (both, "_root_.Canopy.Forest."+n),
        "repeat open": ("open Forest Forest", n),
        "local binder": ("open Forest", n),
        "local only": ("", n),
        "open alias": (renamed, "crop"),
        "hidden": (f"open Forest hiding {n}\nopen Orchard", n),
        "export": ("open Forward", n),
        "export twice": ("open Forward Again", n),
        "duplicate alias": (renamed, f"Forest.{n},crop"),
        "duplicate qualified": ("open Forest", f"{n},Canopy.Forest.{n}"),
        "other role": ("open Forest Swapped", n),
        "untagged": ("open Forest Plain", n),
        "different type": ("open Forest Different", n),
        "current": ("namespace Forest\nopen Canopy.Orchard", n),
        "parent": ("namespace Forest.Sub\nopen Canopy.Orchard", n),
        "current untagged": ("namespace Plain\nopen Canopy.Forest", n),
        "unknown first": (both, "lost,"+n),
        "ambiguous first": (both, n+",lost"),
        "duplicate first": (both, f"Forest.{n},Forest.{n},{n}"),
        "role first": (both, f"Forest.{other},{n}"),
        "no decision first": (both, undecided+","+n),
        "selective": (f"open Forest ({n})\nopen Orchard", n),
        "selective both": (f"open Forest ({n})\nopen Orchard ({n})", n),
        "rename both": (renamed+f"\nopen Orchard renaming {n} → crop", "crop"),
        "export and direct": ("open Forward Forest", n),
        "export and other": ("open Forward Orchard", n),
        "export current": ("namespace Forward\nopen Canopy.Orchard", n),
        "selective current": (f"namespace Forest\nopen Canopy.Orchard ({n})", n),
        "current alias": (f"namespace Forest\nopen Canopy.Orchard renaming {n} → {n}", n),
        "local ambiguous": (both, n),
        "ambiguous after selected": (both, f"Forest.{n},{n}"),
        "protected": ("open Reserved", n),
        "protected plus open": ("open Reserved Forest", n),
        "protected explicit": (f"open Reserved ({n})", n),
        "protected qualified": ("", "Reserved."+n),
        "nearer export": ("namespace Forest.Branch", n),
        "competing exports": ("namespace Both", n),
        "duplicate export": ("open Forward", f"Forest.{n},{n}"),
        "type context": ("open Forest Different", n),
        "root with open": ("open Forest", n),
        "root alone": ("", n),
        "root qualified": (both, "_root_."+n),
        "root shadowed": ("namespace Forest\nopen Canopy.Orchard", n),
    }


def program(src, law):
    text = src + "\n" + PRELUDE
    n, other = ("capacity", "yieldOf") if law else ("yieldOf", "capacity")
    macro = "laws_for% gauge" if law else "rules_for%"
    lines = {}
    variants = cases(n, other, "uncertainLaw" if law else "uncertain")
    if law:
        variants["bad observer"] = ("open Forest Orchard", n)
    for label, (scope, names) in variants.items():
        if label == "root with open":
            text += """end Canopy
@[rule "Root"] def yieldOf (x y : Nat) : Prop := x = y
@[invariant "Root"] def capacity (x : Nat) : Prop := x = 0
namespace Canopy
"""
        text += "section\n" + scope + "\n"
        term = f"({macro} [{names}])"
        if label == "type context" and not law:
            term = f"({term} : Reglur.Rules Nat Nat)"
        if label == "bad observer":
            term = term.replace("gauge", "3")
        result = term + (".map (·.source)" if law else ".requirements.map (·.name)")
        if label.startswith("local"):
            result = f"(let {n} := 3; {result})"
        lines[text.count("\n")+1] = (label, names)
        text += f'#eval IO.println ("{label}: " ++ reprStr ({result}))\n'
        if scope.startswith("namespace"):
            text += "end " + scope.splitlines()[0].split()[1] + "\n"
        text += "end\n"
    return text + "end Canopy\n", lines


def published():
    html = (root / "rulebook/reglur.html").read_text(encoding="utf8")
    catalog = json.loads(html.split('id="book">')[1].split("</script>")[0])["catalog"]
    [entry] = [e for e in catalog if e["id"] == "ReglurSpec.Authoring.requirementName"]
    [src] = re.findall(r"```lean\n(.*?)\n```", entry["description"], re.S)
    assert src == (here / "Canopy.lean").read_text(encoding="utf8").strip()
    return src


def lookup(label, n):
    """Describe the paths offered by the example, before choosing among them."""
    def candidate(ns, route="ordinary"):
        name = f"Canopy.{ns}.{n}" if ns else n
        return f"⟨`{name},.{route}⟩"

    forest, orchard = candidate("Forest"), candidate("Orchard")
    explicit = candidate("Forest", "explicitName")
    protected = candidate("Reserved", "protectedName")
    enclosing, opened, roots = [], [], []
    if label in ("one open", "local binder", "export", "duplicate qualified", "duplicate export"):
        opened = [forest]
    elif label in ("repeat open", "export twice", "export and direct"):
        opened = [forest,forest]
    elif label in ("open alias", "duplicate alias", "absolute"):
        opened = [explicit]
    elif label == "qualified":
        opened = [orchard]
    elif label == "hidden":
        opened = [candidate("Forest","hidden"),orchard]
    elif label in ("two opens", "local ambiguous", "ambiguous first", "ambiguous after selected", "export and other"):
        opened = [forest,orchard]
    elif label == "reversed":
        opened = [orchard,forest]
    elif label in ("selective", "selective both", "rename both"):
        opened = [explicit,orchard if label == "selective" else candidate("Orchard","explicitName")]
    elif label in ("different type", "type context", "other role", "untagged"):
        opened = [forest,candidate({"untagged":"Plain", "other role":"Swapped"}.get(label,"Different"))]
    elif label in ("current", "parent", "export current", "selective current", "current alias"):
        enclosing = ([[]] if label == "parent" else []) + [[forest]]
        opened = [orchard]
    elif label == "current untagged":
        enclosing, opened = [[candidate("Plain")]], [forest]
    elif label == "nearer export":
        enclosing = [[orchard],[forest]]
    elif label == "competing exports":
        enclosing = [[orchard,forest]]
    elif label in ("protected", "protected plus open"):
        opened = [protected] + ([forest] if label == "protected plus open" else [])
    elif label in ("protected explicit", "protected qualified"):
        opened = [candidate("Reserved","explicitName")]
    elif label.startswith("root "):
        roots = [candidate("")]
        if label == "root with open":
            opened = [forest]
        if label == "root shadowed":
            enclosing, opened = [[forest]], [orchard]
    elif label not in ("local only", "unknown first"):
        raise ValueError(label)
    def group(items):
        return "[" + ",".join(items) + "]"
    scope = f"⟨{group(map(group,enclosing))},{group(opened)},{group(roots)}⟩"
    seen = f"[`Canopy.Forest.{n}]" if label.startswith("duplicate") or label == "ambiguous after selected" else "[]"
    eligible = "false" if label == "current untagged" else "true"
    return f"⟨{scope},{eligible},{seen}⟩"


def decisions(path, n, labels):
    search = os.pathsep.join(map(str, [path, root/"rulebook/.lake/build/lib/lean"])) if path == paths[0] else path
    src = """import ReglurSpec.Language
open Lean ReglurSpec.Authoring
def resolution := rules_for% [requirementName]
def selectionCheck := rules_for% [requirementChoice]
def predict (input : RequirementChoice) : String :=
  let names := candidates input.lookup
  let possibilities := [.unknown,.ambiguous,.wrongRole,.duplicate] ++ names.map SelectionResult.chosen
  let resolutions := [.unknown,.ambiguous] ++ names.map NameResolution.selected
  if resolutions.filter (resolution.permits input.lookup) != [resolveRequirement input.lookup] then "invalid resolution"
  else match possibilities.filter (selectionCheck.permits input) with
    | [.unknown] => "unknown"
    | [.ambiguous] => "ambiguous"
    | [.wrongRole] => "role"
    | [.duplicate] => "duplicate"
    | [.chosen name] => name.toString
    | _ => "invalid selection"
set_option maxHeartbeats 1000000
"""
    earlier = {"no decision first":"decision", "role first":"role", "duplicate first":"duplicate",
               "bad observer":"observer"}
    selected = [label for label in labels if label not in earlier]
    inputs = ",".join(lookup(label,n) for label in selected)
    src += f"""#eval IO.println (toJson (([{inputs}] : List RequirementChoice).map fun input =>
  (predict input, (candidates input.lookup).map Name.toString))).compress
"""
    ok, output = compile_source(src, search)
    if not ok:
        raise ValueError(output[:900])
    return {k: (v, []) for k,v in earlier.items()} | dict(zip(selected, json.loads(output.splitlines()[-1]), strict=True))


def compare(src, path, law):
    n = "capacity" if law else "yieldOf"
    text, lines = program(src, law)
    expected = decisions(path,n,[label for label,_ in lines.values()])
    _, output = compile_source(text,path)
    errors = {}
    for match in re.finditer(r"<stdin>:(\d+):(\d+): error.*(?:\n  .*)?",output):
        line = int(match[1])
        assert line in lines, match[0]
        errors.setdefault(line,(int(match[2]),match[0]))
    results = {}
    patterns = {"unknown":"Unknown constant", "ambiguous":"ambiguous identifier", "role":"must be tagged|wrong requirement annotation",
                "duplicate":"already", "decision":"Decidable", "observer":"expected a Reglur.Observer"}
    for line, (label, names) in lines.items():
        verdict, candidates = expected[label]
        if label in predictions:
            original = predictions[label]
            assert verdict == (f"Canopy.{original}.{n}" if original in ("Forest","Orchard") else original)
        if verdict not in patterns:
            name = ("some " if law else "") + "`" + verdict
            if line in errors or f"{label}: [{name}]" not in output.splitlines():
                raise ValueError((label,verdict,errors.get(line)))
        else:
            command = text.splitlines()[line-1]
            column = command.index("["+names+"]")+1
            if verdict == "duplicate" or label == "ambiguous after selected":
                column = command.index(",",column)+1
            if verdict == "observer":
                column = command.index("3 [")
            actual, message = errors.get(line,(-1,"accepted"))
            if actual != column or not re.search(patterns[verdict],message):
                raise ValueError((label, verdict, column, message))
            if verdict == "ambiguous":
                alternatives = re.search(r"interpretations: \[(.*)\]",message)
                assert alternatives and set(alternatives[1].split(", ")) == set(candidates), (message, candidates)
        results[label] = verdict
    return results, len(errors)


if __name__ == "__main__":
    src = published()
    with ThreadPoolExecutor(4) as pool:
        jobs = {(law,path):pool.submit(compare,src,path,law) for law in (True,False) for path in paths}
        for law in (False,True):
            first, second = [jobs[law,path].result() for path in paths]
            assert first == second
            results, failures = first
            print("laws_for%" if law else "rules_for%", len(results)-failures, "qualified identities and",
                  failures, "first diagnostics matched")
