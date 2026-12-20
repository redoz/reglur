"""Use the published rule to predict the first error in each Greenhouse selection."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
import re
from compare import compile_source, here, paths, root
from selection_reading import predict

prelude = """
open Greenhouse
def g : Garden := ⟨[],[]⟩
def m : MapOnly := ⟨[]⟩
def z := 0
def scalar : Reglur.Observer Nat Nat where
  name := "n"
  sees := id
def mapView : Reglur.Observer MapOnly MapOnly where
  name := "zones"
  sees := id
@[domain] structure Bare where
@[domain] structure Rows where
  beds : List Bed
@[domain] structure Undecoded where
  beds : List Bed
  zones : List Zone
def bare : Reglur.Observer Bare Bare where
  name := "bare"
  sees := id
def rows : Reglur.Observer Rows Rows where
  name := "rows"
  sees := id
def raw : Reglur.Observer Undecoded Undecoded where
  name := "raw"
  sees := id
@[relationship .manyToOne]
def hidden (b : Bed) (z : Zone) : Prop := b.number = z.code
@[relationship .manyToOne]
def adjacent (z w : Zone) : Prop := z.code = w.code
abbrev Plot := Garden
def plot : Reglur.Observer Plot Plot where
  name := "plot"
  sees := id
namespace East
@[relationship .manyToOne] def part := located
@[relationship .manyToOne] def shared := located
end East
namespace West
@[relationship .manyToOne] def part := located
def shared := 2
end West
open East West
@[entity key] structure Seed where
  key : Nat → Nat
  phase : Phase
@[domain] structure Packet where
  seeds : List Seed
@[lifecycle Seed.phase] def sowing := watering
def packet : Packet := ⟨[]⟩
def seeds : Reglur.Observer Packet Packet where
  name := "seeds"
  sees := id
example (located : Nat) : domain_valid% g [located] ↔ planted g := Iff.rfl
#guard (domain_laws% bare []).isEmpty
#guard (domain_laws% survey [watering,located,near,watering,located]).map (·.title) ==
  ["survey: Bed.number is unique", "survey: Zone.code is unique",
   "survey: located requires exactly 1 Zone per Bed", "survey: located requires exactly 1 Zone per Bed",
   "survey: Bed.phase follows watering", "survey: Bed.phase follows watering"]
"""


def published():
    html = (root / "rulebook/reglur.html").read_text(encoding="utf8")
    catalog = json.loads(html.split('id="book">')[1].split("</script>")[0])["catalog"]
    [entry] = [e for e in catalog if e["id"] == "ReglurSpec.Validation.Snapshots.firstSelectionIssue"]
    [src] = re.findall(r"```lean\n(.*?)\n```", entry["description"], re.S)
    assert src == (here / "Greenhouse.lean").read_text(encoding="utf8").strip()
    return src


def original():
    for mode in ["valid", "step", "laws"]:
        for view in (["survey", "mapView", "scalar", "g"] if mode == "laws" else ["g","m","z"]):
            for items in [[], ["located"], ["watering"], ["near"], ["Bed"], ["planted"], ["Nat"],
                          ["missing"], ["located","missing"], ["watering","missing"], ["Bed","missing"],
                          ["missing","Bed"], ["located","watering"], ["watering","located"], ["near","near"]]:
                yield mode, view, items, view


def cases():
    yield from original()
    for mode in ["valid", "step", "laws"]:
        view = "survey" if mode == "laws" else "g"
        for items in [["part"], ["shared"], ["East.part"], ["Phase"], ["Garden"], ["hidden"], ["hidden","missing"],
                      ["located","located"], ["watering","watering"], ["Greenhouse.located"], ["near","part"]]:
            yield mode, view, items, view
    for view in ["bare","rows","raw","seeds","mapView","plot","(id survey)"]:
        for items in [[], ["near"], ["hidden"], ["watering"], ["watering","near"],
                      ["hidden","near"], ["watering","adjacent"], ["sowing"], ["sowing","missing"]]:
            yield "laws", view, items, view
    for v, w in [("g","m"), ("m","g"), ("z","g"), ("g","⟨[],[]⟩")]:
        for items in [[], ["watering"], ["missing"]]:
            yield "step", v, items, w
    yield "valid", "packet", [], "packet"
    yield "step", "packet", ["sowing", "missing"], "packet"
    yield "laws", "survey", ["watering","located","watering","located"], "survey"
    yield "laws", "(id g)", ["missing"], "(id g)"


def expression(case):
    mode, view, items, after = case
    args = view + (" " + after if mode == "step" else "")
    return f"domain_{mode}% {args} [{','.join(items)}]"


def request(case):
    mode, view, items, after = case
    rows = {
        "bare": [], "rows": ["Bed"], "m": ["Zone"], "mapView": ["Zone"],
        "seeds": ["Seed"], "packet": ["Seed"], "z": None, "scalar": None
    }.get(view, ["Bed","Zone"])
    collections = "none" if rows is None else "some [" + ",".join(
        f'("{name}",{json.dumps(name != "Seed")})' for name in rows) + "]"
    roles = {
        "located": '.relation "Bed" "Zone" true true', "near": '.relation "Bed" "Zone" false false',
        "hidden": '.relation "Bed" "Zone" true false', "adjacent": '.relation "Zone" "Zone" true false',
        "watering": '.life "Bed" true', "sowing": '.life "Seed" false',
        "missing": ".unknown", "part": ".ambiguous", "shared": ".ambiguous",
        "East.part": '.relation "Bed" "Zone" true false',
    }
    terms = [roles.get(item.removeprefix("Greenhouse."), ".other") for item in items]
    return (f"⟨.{mode},{json.dumps(view not in ['g','(id g)'])},{json.dumps(after in [view,'⟨[],[]⟩'])},"
            f"{collections},[{','.join(terms)}],{json.dumps(view not in ['bare','rows','raw','seeds','packet'])}⟩")


def decisions(path, inputs):
    search = os.pathsep.join(map(str, [path, root / "rulebook/.lake/build/lib/lean"])) if path == paths[0] else path
    source = """import ReglurSpec.Snapshots
open Lean ReglurSpec.Validation.Snapshots
def choices := rules_for% [firstSelectionIssue]
def locations := rules_for% [selectionLocation]
def describe : Option SelectionIssue → String
  | none => "ok"
  | some .observer => "observer"
  | some .differentTypes => "types"
  | some .snapshot => "domain"
  | some (.unknown i) => s!"unknown {i}"
  | some (.ambiguous i) => s!"ambiguous {i}"
  | some (.role i) => s!"role {i}"
  | some (.collection i entity) => s!"collection {i} {entity}"
  | some .equality => "equality"
  | some .decision => "decision"
  | some .decoder => "decoder"
def prediction (r : DomainRequest) : String :=
  let issue := selectionIssue r
  if !choices.permits r issue then "inconsistent"
  else match issue with
    | none => "ok"
    | some error =>
      let sites := [SelectionSite.observer, .expression] ++
        (List.range r.selected.length).map fun i => .item (i+1)
      match sites.filter (locations.permits error) with
      | [.expression] => describe issue ++ ":macro"
      | [.observer] => describe issue ++ ":observer"
      | [.item i] => describe issue ++ ":" ++ toString i
      | _ => "invalid location"
set_option maxHeartbeats 2000000
"""
    for start in range(0, len(inputs), 30):
        requests = ",".join(map(request, inputs[start:start+30]))
        source += f'#eval IO.println (toJson (([{requests}] : List DomainRequest).map prediction)).compress\n'
    ok, output = compile_source(source, search)
    if not ok:
        raise ValueError(output[:900])
    verdicts = [label for line in output.splitlines() if line.startswith("[") for label in json.loads(line)]
    assert len(verdicts) == len(inputs)
    return verdicts


def compare(path, src, inputs):
    verdicts = decisions(path, inputs)
    commands = ["#check " + expression(c) for c in inputs]
    for mode, args in [("valid","g"), ("step","g g"), ("laws","survey")]:
        commands.append(f"#check domain_{mode}% {args} [located,]")
        verdicts.append("syntax:token")
    base = src + prelude
    ok, output = compile_source(base, path)
    if not ok:
        raise ValueError(output[:800])
    errors = {}
    for start in range(0, len(commands), 70):
        batch = commands[start:start+70]
        _, text = compile_source(base + "\n".join(batch) + "\n", path)
        for match in re.finditer(r"<stdin>:(\d+):(\d+): error.*(?:\n  .*)?", text):
            line = int(match[1]) - base.count("\n") - 1
            assert 0 <= line < len(batch), match[0]
            errors.setdefault(start + line, (int(match[2]), match[0]))
    for i, (cmd, verdict) in enumerate(zip(commands, verdicts, strict=True)):
        if verdict == "ok":
            assert i not in errors, (cmd, errors.get(i))
            continue
        problem, site = verdict.split(":")
        cause, *args = problem.split()
        column = cmd.index("domain_")
        if site.isdigit():
            column = cmd.rindex("[") + 1
            for _ in range(int(site)-1):
                column = cmd.index(",",column)+1
        if site == "observer":
            column = cmd.index("% ") + 2
        if site == "token":
            column = cmd.index("]")
        if cause == "role":
            fragment = {"valid": "@[relationship", "step": "@[lifecycle",
                        "laws": "relationship or lifecycle"}[inputs[i][0]]
        else:
            fragment = {"observer": "Reglur.Observer", "types": "same type", "domain": "@[domain]",
                        "unknown": "Unknown constant", "ambiguous": "ambiguous identifier",
                        "collection": "no collection of", "decision": "Decidable", "equality": "DecidableEq",
                        "decoder": "FromJson", "syntax": "expected identifier"}[cause]
        col, error = errors.get(i, (-1, "accepted"))
        if col != column or fragment not in error or (cause == "collection" and args[1] not in error):
            raise ValueError((path,cmd,verdict,column,error))
    return verdicts


if __name__ == "__main__":
    inputs = list(cases())
    src = published()
    with ThreadPoolExecutor(2) as pool:
        a, b = pool.map(lambda path: compare(path, src, inputs), paths)
    assert a == b
    changed = sum(predict(mode,view,items) != actual.split(":")[0].split()[0]
                  for (mode,view,items,_),actual in zip(original(),a))
    print(f"Greenhouse: {changed} first-reading corrections, {len(inputs)} published decisions, "
          f"{a.count('ok')} accepted and {len(a)-a.count('ok')} first errors matched by cause, line and column")
