"""Compare checked propositions and their decisions, without loading Reglur in the second process."""
from itertools import product
import json
import os
import re
import subprocess

from publication import here, invoke, lean, reference

build = here.parent / ".lake/independent/propositions"


def sources(name):
    source = (here.parent / f"Fixtures/{name}.lean").read_text(encoding="utf-8")
    return [(reference, source), (build, source.replace("import Reglur", "import Domain"))]


def compare(name, program, expected):
    for path, source in sources(name):
        output = invoke(path, ["--stdin"], source + program)
        actual = json.loads(output.splitlines()[-1])
        if len(actual) != len(expected):
            raise ValueError(f"{name}: wrong number of cases from {path}")
        for i, (found, wanted) in enumerate(zip(actual, expected)):
            if found != wanted:
                raise ValueError(f"{name} pair {i} from {path}: {found} != {wanted}")
    for column in zip(*expected):
        if set(column) != {False, True}:
            raise ValueError(f"{name}: missing positive or negative control")
    print(f"{name}: both compilers matched {len(expected)} pairs × {len(expected[0])} propositions")


def fleet():
    # Each bike is (number, home, phase). Include duplicates in both orders.
    bikes = [(1, 1, "ready"), (1, 1, "out"), (1, 1, "retired"), (2, 1, "ready"),
             (3, 1, "out"), (2, 2, "ready")]
    groups = [[], *[[b] for b in bikes], [bikes[0], bikes[2]], [bikes[2], bikes[0]],
              [bikes[0], bikes[3]], [bikes[0], bikes[5]], [bikes[0], bikes[3], bikes[4]]]
    samples = list(product([[], [1], [1, 1], [1, 2]], groups))
    literals = []
    for stations, rows in samples:
        ss = ",".join(f"⟨{n}⟩" for n in stations)
        bs = ",".join(f"⟨{n},{h},.{s}⟩" for n, h, s in rows)
        literals.append(f"⟨[{ss}],[{bs}]⟩")
    program = """
open Fleet Fleet.Hire Lean
def samples : List Register := [SAMPLES]
#eval IO.println (toJson (samples.flatMap fun a => samples.map fun b => [
  decide (domain_valid% b []),
  decide (domain_valid% b [basedAt]),
  decide (domain_step% a b [service]),
  decide (domain_valid% b [basedAt] ∧ domain_step% a b [service])
])).compress
""".replace("SAMPLES", ",".join(literals))
    expected = []
    allowed = {"ready": {"ready", "out", "retired"}, "out": {"out", "ready"}, "retired": {"retired"}}
    for (_, old), (stations, rows) in product(samples, repeat=2):
        keys = len(set(stations)) == len(stations) and len({b[0] for b in rows}) == len(rows)
        homes = [b[1] for b in rows]
        assigned = keys and set(homes) == set(stations) and all(homes.count(s) <= 2 for s in stations)
        permitted = True
        for n, _, state in rows:
            previous = [s for k, _, s in old if k == n]
            permitted &= all(state in allowed[s] for s in previous) if previous else state == "ready"
        expected.append([keys, assigned, permitted, assigned and permitted])
    compare("Fleet", program, expected)


def roster():
    program = """
open Roster Lean
def teams : List Team :=
  let states := [Availability.free,.busy]
  let workers := [1,2].flatMap fun badge => [1,2].flatMap fun mentor =>
    states.flatMap fun shift => states.map fun training =>
      Worker.mk badge mentor shift training
  ⟨[]⟩ :: workers.map (fun w => ⟨[w]⟩) ++
    [⟨[⟨1,2,.free,.busy⟩,⟨2,1,.busy,.free⟩]⟩, ⟨[⟨1,2,.free,.busy⟩,⟨2,2,.busy,.free⟩]⟩]
#eval IO.println (toJson (teams.flatMap fun a => teams.map fun b => [
  decide (domain_valid% b [trainedBy,trainedBy]),
  decide (domain_step% a b [work]),
  decide (domain_step% a b [induction]),
  decide (domain_step% a b [work,induction,work])
])).compress
"""
    people = product([1, 2], [1, 2], [0, 1], [0, 1])
    teams = [[], *[[p] for p in people], [(1, 2, 0, 1), (2, 1, 1, 0)], [(1, 2, 0, 1), (2, 2, 1, 0)]]
    expected = []
    for old, new in product(teams, repeat=2):
        paired = sorted(p[0] for p in new) == sorted(p[1] for p in new)
        previous = {p[0]: p[3] for p in old}
        shift = all(p[0] in previous or p[2] == 0 for p in new)
        induction = all(p[3] <= previous[p[0]] if p[0] in previous else p[3] == 1 for p in new)
        expected.append([paired, shift, induction, shift and induction])
    compare("Roster", program, expected)


def invalid():
    prelude = """
open Fleet Fleet.Hire
@[domain] structure Stations where
  stations : List Station
@[relationship (per b := .any) (per s := .any)]
def optionalHome (b : Bike) (s : Station) : Prop := b.home = s.code
"""
    expressions = [
        "domain_valid% r [service]", "domain_step% r r [basedAt]",
        "domain_valid% s [optionalHome]", "domain_step% s s [service]",
        "domain_step% r s []", "domain_valid% m []", "domain_step% m m []",
    ]
    for path, source in sources("Fleet"):
        text = source + prelude
        first = text.count("\n") + 1
        for expr in expressions:
            text += f"#check fun (r : Register) (s : Stations) (m : Model) => {expr}\n"
        p = subprocess.run([lean, "--stdin"], cwd=here, env=dict(os.environ, LEAN_PATH=str(path)),
                           input=text, capture_output=True, text=True, encoding="utf-8", timeout=120)
        errors = {int(n) for n in re.findall(r"<stdin>:(\d+):\d+: error", p.stdout)}
        if p.returncode != 1 or errors != set(range(first, first + len(expressions))):
            raise ValueError(p.stdout + p.stderr)
    print(f"Fleet: both compilers rejected all {len(expressions)} invalid uses")


if __name__ == "__main__":
    build.mkdir(parents=True, exist_ok=True)
    for module in ("Second", "Domain"):
        invoke(build, [module + ".lean", "-o", build / (module + ".olean")])
    fleet()
    roster()
    invalid()
