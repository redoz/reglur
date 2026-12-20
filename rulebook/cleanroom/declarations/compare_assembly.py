"""Assemble the published Quay source on isolated Lean import paths."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
import re
import subprocess
from tempfile import TemporaryDirectory
from pathlib import Path

from assembly_reading import actions, collect, fields, generated, select
from compare import compile_source, here, lean, paths, root


def published():
    html = (root / "rulebook/reglur.html").read_text(encoding="utf8")
    catalog = json.loads(html.split('id="book">')[1].split("</script>")[0])["catalog"]
    [entry] = [e for e in catalog if e["id"] == "ReglurSpec.Authoring.assemblyProblem"]
    [source] = re.findall(r"```lean\n(.*?)\n```", entry["description"], re.S)
    if source != (here / "Quay.lean").read_text(encoding="utf8").strip():
        raise ValueError("republish Quay")
    return source


adapter = """
open Lean
#eval IO.println (Json.mkObj [
  ("file",(Json.parse BOOK.vocabulary.get!).toOption.get!),
  ("catalog",(Json.parse BOOK.catalog).toOption.get!),
  ("start",toJson BOOK.start.ships),
  ("bounds",toJson [BOOK.randomScenarios,BOOK.shortest,BOOK.longest]),
  ("picker",toJson BOOK.pickAction.isSome),
  ("chapters",toJson (BOOK.chapters.map fun c => (c.name.toString,c.title,c.description))),
  ("examples",toJson BOOK.examples.toOption)]).compress
"""

other = """
namespace Inland
structure Lake where
  boats : Nat := 0
@[action] def Lake.dock (m : Lake) : Reglur.Outcome Lake Nat String := ⟨0, [], m⟩
declare_actions
end Inland
"""


def accepted(s):
    head = s.split("declare_rulebook")[0]
    defaults = head + 'declare_rulebook "Quay"\nend Quay'
    yield "reordered", s
    yield "defaults", defaults
    yield "empty block", defaults.replace('"Quay"', '"" where')
    yield "expressions", s.replace("longest := 8", "pickAction := none\n  longest := 2 * 4")
    yield "picker", s.replace("laws := []", "pickAction := some (fun _ => pure (.arrive 2))")
    yield "model defaults", s.replace(" starting from { ships := 4 }", "")
    yield "two sets", s.replace("declare_rulebook", other + "declare_rulebook")
    yield "fallback", s.replace("declare_rulebook", "namespace Edition\ndeclare_rulebook").replace(
        "end Quay", "end Edition\nend Quay")
    yield "same title", s.replace("declare_actions", 'namespace Berth\nchapter "Traffic"\nend Berth\ndeclare_actions')
    yield "late action", s.replace("declare_rulebook", """@[action]
def Model.turn (m : Model) : Reglur.Outcome Model Nat String := ⟨0, [], m⟩
declare_rulebook""")


def check_book(case):
    name, src = case
    namespace = "Quay.Edition" if name == "fallback" else "Quay"
    sets = ["Quay", "Quay.Inland"] if name == "two sets" else ["Quay"]
    assert select(namespace, sets) == "Quay"
    books = []
    for path in paths:
        ok, out = compile_source(src + adapter.replace("BOOK", namespace + ".rulebook"), path)
        if not ok:
            raise ValueError((name, out[:600]))
        books.append(json.loads(out.splitlines()[-1]))
    a, b = books
    if a != b:
        raise ValueError((name, [(k, a[k], b[k]) for k in a if a[k] != b[k]]))
    start = 0 if name == "model defaults" else 4
    assert a["start"] == start and a["examples"][0]["steps"][0]["response"] == start + 1
    assert a["bounds"] == ([0, 5, 35] if name in {"defaults", "empty block"} else [0, 2, 8])
    assert a["picker"] == (name == "picker")
    assert [step["name"] for step in a["file"]["actions"]] == ["arrive"]
    assert len(a["chapters"]) == {"same title": 2, "fallback": 0}.get(name, 1)


def rejected(s):
    before = s.split("declare_rulebook")[0]
    book = 'declare_rulebook "Quay" where\n'
    for key in sorted(fields["declare_rulebook"] | generated | {"colour", "metadata", "file"}):
        keys = [key, key] if key in fields["declare_rulebook"] else [key]
        yield from bad_fields(before + book, keys)
    for keys in [["laws", "unknown", "laws"], ["laws", "laws", "unknown"]]:
        yield from bad_fields(before + book, keys)
    yield from bad_fields(before + "@[observer] def bad := false\n" + book, ["colour"])
    yield before + book + "  laws := false\nend Quay", "laws := false", "type mismatch"
    yield s.replace("end Quay", book + "  bad := true\nend Quay"), "declare_rulebook", "already"
    yield "import Reglur\n" + book + "  bad := true", "declare_rulebook", "no actions"
    yield before + other + "namespace Edition\n" + book + "  bad := true", "declare_rulebook", "more than one"
    yield before + "declare_actions", "declare_actions", "no (rules|actions)"
    yield before + "declare_actions starting from false", "declare_actions", "no (rules|actions)"
    yield 'import Reglur\nchapter ""', "chapter", "namespace"
    chapter = 'import Reglur\nnamespace Dock\nchapter "Dock"\n'
    yield chapter + 'chapter "Dock"', "chapter", "already"
    yield chapter + 'chapter "  "', "chapter", "title"
    yield chapter + 'chapter "Other" where\n  about := "name"', "where", "description"
    yield 'import Reglur\nnamespace Dock\nchapter "X" where\n  description := "one"\n  description := "two"', "description", "unexpected"
    base = before.split("declare_actions")[0]
    for model, step in [("Lake", "dock"), ("Lake", "arrive"), ("Model", "arrive")]:
        src = base + other.split("declare_actions")[0].replace("Lake.dock", "Lake." + step)
        if model == "Model":
            src = src.replace("m : Lake", "m : Model").replace("Outcome Lake", "Outcome Model")
        try:
            actions([("Model", "arrive"), (model, step)], [])
        except ValueError as err:
            yield src + "declare_actions", "declare_actions", {"steps": "distinct", "models": "different models"}[str(err)]
    for response, notice in [("Bool", "String"), ("Nat", "Bool")]:
        yield (base + f"@[action] def Model.leave (m : Model) : Reglur.Outcome Model {response} {notice} := "
               "⟨default, [], m⟩\ndeclare_actions"), "declare_actions", "outcome"


def bad_fields(prefix, keys):
    try:
        collect("declare_rulebook", [(k, False) for k in keys])
    except ValueError as err:
        reason, key = str(err).split(":")
        text = prefix + "".join(f"  {k} := false\n" for k in keys) + "end Quay"
        yield text, key + " :=", "already" if reason == "repeated" else "unknown"
    else:
        raise AssertionError(keys)


def check_error(case):
    src, marker, reason = case
    line = max(i for i, text in enumerate(src.splitlines(), 1) if marker in text)
    for path in paths:
        ok, out = compile_source(src, path)
        error = next((l for l in out.splitlines() if "error" in l), "")
        if ok or not error.startswith(f"<stdin>:{line}:") or not re.search(reason, error, re.I) or "PANIC" in out:
            raise ValueError((path, line, reason, src[-180:], out[:350]))


def check_requirements():
    cases = []
    for count, local, existing in [(0, False, False), (2, False, True), (2, True, True),
                                   (1, False, False), (2, True, False)]:
        for keys in [[], ["longest", "laws"], ["start"], ["laws", "laws", "other"],
                     ["other", "laws", "laws"]]:
            try:
                select("Quay", (["Quay"] if local else []) + ["A", "B"][:count - int(local)])
                if existing:
                    problem = "some .existingBook"
                else:
                    collect("declare_rulebook", [(k, 0) for k in keys])
                    problem = "none"
            except ValueError as err:
                reason, _, key = str(err).partition(":")
                problem = {"missing": "some .missingActions", "ambiguous": "some .ambiguousActions"}.get(
                    reason, f'some (.{reason} "{key}")')
            request = f"⟨{count}, {json.dumps(local)}, {json.dumps(existing)}, {json.dumps(keys)}⟩"
            cases.append(f"example : assemblyProblem {request} ({problem}) := by unfold assemblyProblem; decide")
    text = "import ReglurSpec.Language\nopen ReglurSpec.Authoring\n" + "\n".join(cases)
    ok, out = compile_source(text, os.pathsep.join(map(str, [paths[0], root / "rulebook/.lake/build/lib/lean"])))
    if not ok:
        raise ValueError(out[:450])
    print(f"Published assembly rule matched {len(cases)} precedence decisions")


def check_imports(source, path):
    with TemporaryDirectory() as directory:
        search = os.pathsep.join([directory, str(path)])
        for module in ["East", "West"]:
            file = Path(directory) / (module + ".lean")
            file.write_text('import Reglur\nnamespace Quay.Berth\nchapter "Berth"\nend Quay.Berth\n',
                            encoding="utf8")
            subprocess.run([lean, "--root=" + directory, "-o", file.with_suffix(".olean"), file], cwd=here,
                           env=dict(os.environ, LEAN_PATH=search), timeout=40, check=True)
        combined = source.replace("import Reglur", "import East\nimport West")
        bad_view = combined.replace("declare_rulebook", """@[observer] def count : Reglur.Observer Model Nat where
  name := "ships"
  sees m := m.ships
declare_rulebook""")
        bad_link = combined.replace("\nnamespace Quay", """
@[invariant "Outside"] def external (n : Nat) : Prop := n = n
namespace Quay""", 1).replace('scenario "One arrival"', 'scenario "One arrival", illustrates [external]')
        for text, reason in [(combined, "chapter"),
                             (bad_view, "structure"),
                             (bad_link, "chapter"),
                             (combined.replace("longest := 8", "size := 8"), "unknown")]:
            ok, out = compile_source(text, search)
            first = next((line for line in out.splitlines() if "error" in line), "")
            if ok or reason not in first.lower():
                raise ValueError(out[:450])
        outside = combined.replace("Quay", "Estuary")
        ok, out = compile_source(outside + adapter.replace("BOOK", "Estuary.rulebook"), search)
        if not ok or len(json.loads(out.splitlines()[-1])["chapters"]) != 1:
            raise ValueError(out[:450])


if __name__ == "__main__":
    check_requirements()
    source = published()
    with ThreadPoolExecutor(4) as pool:
        books = list(pool.map(check_book, accepted(source)))
        errors = list(pool.map(check_error, rejected(source)))
        list(pool.map(lambda p: check_imports(source, p), paths))
    print(f"Quay: both compilers matched {len(books)} assembled books and {len(errors)} first errors by line and reason")
    print("Sibling chapter imports: matched field and view before duplicate, duplicate before link, and outside scope")
