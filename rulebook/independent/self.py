"""Compile the unmodified self-rulebook with a replacement import Reglur."""
import difflib
import json
import os
import re
import sys
from publication import here, invoke, lines, reference

root = here.parent
build = root / ".lake/independent/self"
compiled = {}

# Compare individual checks even when another check has already failed.
verdicts = """
#eval show IO Unit from do
  let mut results := #[]
  for script in rulebook.scripts do
    for step in script.steps do
      for action in step.actions do
        for answer in [Response.accepted,.rejected,.includeChapter,.omitChapter,.ambiguous,.conflict] do
          let seen : Reglur.Seen := {
            action := some (toJson action), returned := toJson answer,
            announced := .null, before := [], after := []}
          let row ← rulebook.laws.mapM fun law => IO.ofExcept (law.check seen)
          results := results.push row
  IO.println (toJson results).compress
"""


def compile_module(name):
    if name in compiled:
        return compiled[name]
    path = name.replace(".", "/") + ".lean"
    directory = root if name.startswith(("Fixtures.", "ReglurSpec")) else here
    source = directory / path
    text = source.read_text(encoding="utf-8")
    deps = re.findall(r"^import ([\w.]+)$", text, re.M)
    inputs = [source, *(compile_module(d) for d in deps if d != "Lean")]
    inputs.extend(source.parent / p for p in re.findall(r'include_str "([^"]+)"', text))
    obj = (build / path).with_suffix(".olean")
    obj.parent.mkdir(exist_ok=True, parents=True)
    if not obj.exists() or any(p.stat().st_mtime_ns > obj.stat().st_mtime_ns for p in inputs):
        print(name, flush=True)
        obj.unlink(missing_ok=True)
        invoke(build, ["-R", directory, source, "-o", obj])
    compiled[name] = obj
    return obj


def compare(label, expected, actual):
    log = build / f"{label}.diff"
    log.unlink(missing_ok=True)
    if expected != actual:
        diff = difflib.unified_diff(lines(expected), lines(actual), "Reglur", "Second", n=1, lineterm="")
        log.write_text("\n".join(diff), encoding="utf-8")
        raise ValueError(f"{label} differs: see {log}")
    print(f"{label} matched")


def main():
    for name in sys.argv[1:] or ["ReglurSpec"]:
        compile_module(name)
    if "ReglurSpec" not in compiled:
        return
    header = """import ReglurSpec
open Lean ReglurSpec
#eval IO.println (toJson (rulebook.chapters.map fun c =>
  (c.name.toString,c.references.map Name.toString))).compress
"""
    ref = os.pathsep.join(map(str, [root / ".lake/build/lib/lean", reference]))
    adapter = (here / "Reference.lean.in").read_text(encoding="utf-8").replace("BOOK", "ReglurSpec")
    refs, expected, checks = map(json.loads, invoke(ref, ["--stdin"], header + adapter + verdicts).splitlines()[-3:])
    output = invoke(build, ["--stdin"], header + adapter + """
#eval do IO.println (← rulebook.exportJson).compress
#eval do IO.println (← IO.ofExcept (rulebook.edition rulebook.metadata)).compress
""" + verdicts)
    dependencies, public_run, run, edition, findings = map(json.loads, output.splitlines()[-5:])
    compare("references", refs, dependencies)
    compare("verdicts", checks, findings)
    if not findings or not findings[0] or not all(set(column) == {True, False, None} for column in zip(*findings)):
        raise ValueError("Every requirement should pass, fail and be inapplicable")
    print(len(findings), "proposed responses x", len(findings[0]), "laws")
    compare("execution", expected, run)
    compare("public-interface", expected, public_run)
    html = (root / "reglur.html").read_text(encoding="utf-8")
    published = json.loads(html.split('id="book">')[1].split("</script>")[0])
    del published["generatorVersion"]
    compare("edition", published, edition)
    print(len(compiled), "modules,", len(edition["catalog"]), "entries,",
          len(run["scripts"]), "scripts,", len(edition["checks"]), "checks")


if __name__ == "__main__":
    main()
