"""Compile every source file in a new Lean process. Never share object files between compilers."""
import difflib
import json
import os
import re
import subprocess

from publication import here, invoke, lean, lines, reference

build = here.parent / ".lake/independent/modules"
fixtures = here.parent / "Fixtures/Harbor"
order = ["Registry", "Sailing", "Return", "Actions", "Departures", "Arrivals", "Review", "Book"]

domain_cases = """
open Harbor.Registry Harbor.Voyages.Outbound
def samples : List Register :=
  let home : Boat := ⟨"Iris",1,.berthed⟩
  let out := {home with position := Position.sailing}
  [⟨[],[]⟩, ⟨[],[home]⟩, ⟨[⟨1⟩],[home]⟩, ⟨[⟨1⟩],[out]⟩,
   ⟨[⟨1⟩],[home,{home with name := "Rose"}]⟩, ⟨[⟨1⟩,⟨1⟩],[home]⟩]
example (r : Register) : allocated r ↔ domain_valid% r [assigned] := Iff.rfl
example (a b : Register) : Policy.startsAlongside a b ↔ domain_step% a b [journey] := Iff.rfl
#eval IO.println (toJson (samples.flatMap fun a => samples.map fun b =>
  [decide (domain_valid% b [assigned]),decide (domain_step% a b [journey])])).compress
"""


def published_sources():
    html = (here.parent / "reglur.html").read_text(encoding="utf-8")
    book = json.loads(html.split('id="book">')[1].split("</script>")[0])
    item = next(x for x in book["catalog"] if x["id"] == "ReglurSpec.Composition.visible")
    blocks = re.findall(r"Fixtures/Harbor/(\w+)\.lean\n\n```lean\n(.*?)\n```", item["description"], re.S)
    if [name for name, _ in blocks] != order:
        raise ValueError("Missing or reordered Harbor sources in the published chapter")
    for name, text in blocks:
        if text != (fixtures / f"{name}.lean").read_text(encoding="utf-8").strip():
            raise ValueError(f"Stale {name} example: regenerate the reading edition")
    return {name: text + "\n" for name, text in blocks}


class Compiler:
    def __init__(self, second):
        self.second = second
        self.root = build / ("Second" if second else "Reglur")
        self.folder = self.root / "Fixtures/Harbor"
        self.folder.mkdir(parents=True, exist_ok=True)
        self.path = str(self.root) if second else os.pathsep.join(map(str, [self.root, reference]))

    def compile(self, name, text):
        file = self.folder / f"{name}.lean"
        if self.second:
            text = text.replace("import Reglur", "import Publication")
        file.write_text(text, encoding="utf-8")
        invoke(self.path, ["-R", self.root, file, "-o", file.with_suffix(".olean")])

    def read(self, name, namespace, text):
        # Capture metadata in the assembly module. Read the resulting book in a consumer.
        if self.second:
            text += f"""
namespace {namespace}
publish_edition
def dependencies := chapter_references%
end {namespace}
"""
        self.compile(name, text)
        consumer = f"import Fixtures.Harbor.{name}\nopen Lean {namespace}\n"
        if self.second:
            consumer += """
#eval IO.println (toJson dependencies).compress
#eval do IO.println (← rulebook.exportJson).compress
#eval do IO.println (← IO.ofExcept (rulebook.edition publication)).compress
"""
            refs, run, edition = map(json.loads, invoke(self.path, ["--stdin"], consumer).splitlines()[-3:])
        else:
            file = self.folder / f"{name}.html"
            file.unlink(missing_ok=True)
            consumer += f'#eval rulebook.main ["report",{json.dumps(str(file))}]\n'
            consumer += """
#eval IO.println (toJson (rulebook.chapters.map fun c =>
  (c.name.toString,c.references.map Name.toString))).compress
"""
            consumer += (here / "Reference.lean.in").read_text(encoding="utf-8").replace("BOOK", namespace)
            refs, run = map(json.loads, invoke(self.path, ["--stdin"], consumer).splitlines()[-2:])
            edition = json.loads(file.read_text(encoding="utf-8").split('id="book">')[1].split("</script>")[0])
            del edition["generatorVersion"]
        return {"references": dict(refs), "run": run, "edition": edition}

    def domain(self):
        text = "import Fixtures.Harbor.Book\nopen Lean\n" + domain_cases
        return json.loads(invoke(self.path, ["--stdin"], text).splitlines()[-1])

    def rejected(self, text):
        p = subprocess.run([lean, "--stdin"], cwd=here, env=dict(os.environ, LEAN_PATH=self.path),
                           input=text, capture_output=True, text=True, encoding="utf-8", timeout=120)
        if p.returncode != 1 or "error" not in p.stdout:
            raise ValueError(f"{self.root.name} accepted invalid assembly:\n{text}\n{p.stdout}{p.stderr}")


def compare(compilers, name, text, namespace="Harbor"):
    actual, expected = [c.read(name, namespace, text) for c in compilers]
    if actual != expected:
        raise ValueError("\n".join(difflib.unified_diff(lines(expected), lines(actual), "Reglur", "Second", n=1)))
    scripts = actual["run"]["scripts"]
    steps = sum(len(s["steps"]) for s in scripts)
    print(f"{name}: {len(actual['edition']['catalog'])} declarations, {len(scripts)} scripts, "
          f"{steps} steps, broken={actual['run']['broken']}", flush=True)
    return actual


def check_links(edition):
    targets = {x["id"]: x["targets"] for x in edition["catalog"] if "targets" in x}
    expected = {
        "Harbor.Review.keys": ["Harbor.Registry.identified"],
        "Harbor.Voyages.Outbound.once": ["Harbor.Voyages.Outbound.Policy.startsAlongside"],
        "Harbor.Voyages.roundTrip": ["Harbor.Registry.allocated"],
    }
    if targets != expected or edition["checkSources"] != [
        "Harbor.Registry.allocated", "Harbor.Voyages.Outbound.Policy.startsAlongside"
    ]:
        raise ValueError(f"Unexpected Harbor evidence: {targets}, {edition['checkSources']}")
    print("Harbor: 2 illustration links, 2 executable checks and 1 cross-chapter proof matched")


def main():
    files = published_sources()
    second, reglur = compilers = [Compiler(True), Compiler(False)]
    for module in ("Second", "Domain", "Readings", "Effects", "Publication"):
        invoke(second.path, [module + ".lean", "-o", second.root / (module + ".olean")])
    for c in compilers:
        c.compile("Weather", (fixtures / "Weather.lean").read_text(encoding="utf-8"))
    compare(compilers, "Forecast", (fixtures / "Forecast.lean").read_text(encoding="utf-8"), "Weather")
    for name in order[:-1]:
        for c in compilers:
            c.compile(name, files[name])
    book = files["Book"]
    base = compare(compilers, "Book", book)
    check_links(base["edition"])
    if base["run"]["broken"] or len(base["run"]["scripts"]) != 2:
        raise ValueError("Expected two valid Harbor scripts")
    cases = second.domain()
    if cases != reglur.domain() or len(cases) != 36 or not all(set(c) == {False, True} for c in zip(*cases)):
        raise ValueError("Imported domain propositions disagree or lack a negative control")
    print("Imported snapshot and lifecycle propositions matched by definitional equality and on 36 pairs")
    mixed = compare(compilers, "Mixed", "import Fixtures.Harbor.Forecast\n" + book)
    if mixed != base:
        raise ValueError("An unrelated book changed Harbor")
    imports, body = book.split("namespace Harbor", 1)
    combined = compare(compilers, "Combined", imports + """
namespace Harbor
def departures := laws_for% manifest [Registry.allocated,Voyages.Outbound.Policy.startsAlongside]
def assignments := domain_laws% manifest [Registry.assigned]
declare_rulebook "Harbor" where
  laws := departures.reverse ++ assignments ++ departures.take 1
end Harbor
""")
    sources = base["edition"]["checkSources"]
    if combined["edition"]["checkSources"] != sources[::-1] + [None] * 4 + sources[:1]:
        raise ValueError("Law composition lost order, repeated sources or derived checks")
    if combined["run"] != base["run"]:
        raise ValueError("Consistent additional checks changed execution")
    reversed_imports = "\n".join(reversed(imports.strip().splitlines())) + "\n"
    reverse = compare(compilers, "Reversed", reversed_imports + "namespace Harbor" + body)
    if reverse["run"]["scripts"] != base["run"]["scripts"][::-1]:
        raise ValueError("Sibling scenario modules did not follow import order")
    if reverse["run"]["vocabulary"] != base["run"]["vocabulary"]:
        raise ValueError("An importing module reordered the action cases")
    extra = """
namespace Visitors
open Harbor Reglur.Scenario
@[scenario "A visitor departs"] def sail : Harbor.Scenario Unit := do depart "Iris"
end Visitors
namespace Harbor.Registry
@[invariant "All boats stay in port"]
def inPort (r : Register) : Prop := ∀ b ∈ r.boats, b.position = .berthed
end Harbor.Registry
"""
    extended = compare(compilers, "Restricted", imports + extra + "namespace Harbor" +
                       body.replace("[Registry.allocated,", "[Registry.inPort,Registry.allocated,"))
    if not extended["run"]["broken"] or len(extended["run"]["scripts"]) != 3:
        raise ValueError("Expected the added law to fail on departure and the visitor script to be present")
    compare(compilers, "OnlySet", 'import Fixtures.Harbor.Actions\nnamespace Guide\n'
            'declare_rulebook "Guide"\nend Guide\n', "Guide")
    for c in compilers:
        c.rejected(imports + 'namespace Harbor.Registry\nchapter "Duplicate"\nend Harbor.Registry')
        c.rejected(imports + 'import Fixtures.Harbor.Forecast\nnamespace Other\ndeclare_rulebook "Ambiguous"\nend Other')
        for i in (1, 2):
            c.compile(f"Duplicate{i}", 'import Fixtures.Harbor.Registry\nnamespace Harbor.Test\n'
                      'chapter "Trial"\nend Harbor.Test\n')
        c.rejected("import Fixtures.Harbor.Duplicate1\nimport Fixtures.Harbor.Duplicate2\n" + book)
        c.rejected(imports + 'namespace Other\ndeclare_rulebook "Outside"\nend Other')
    # Import the other model before producing the action set, not just before assembly.
    early = book
    for c in compilers:
        c.compile("EarlyActions", "import Fixtures.Harbor.Forecast\n" + files["Actions"])
        for name in ("Departures", "Arrivals"):
            c.compile("Early" + name, files[name].replace("Harbor.Actions", "Harbor.EarlyActions"))
    for name in ("Departures", "Arrivals"):
        early = early.replace("Harbor." + name, "Harbor.Early" + name)
    if compare(compilers, "Early", early) != base:
        raise ValueError("An unrelated model changed declare_actions")
    print("Both compilers rejected duplicate chapters (local and sibling), ambiguity and out-of-book links")


if __name__ == "__main__":
    main()
