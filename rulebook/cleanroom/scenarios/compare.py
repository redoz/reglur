"""Compare declaration-time checks on the scenario sources in the published book."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
book = here.parents[1]
reference = book.parent / ".lake/build/lib/lean"
lean = shutil.which("lean") or Path.home() / ".elan/bin/lean"

candidate_listing = """
run_meta do IO.println (Lean.toJson (Reglur.scripts.getState (← Lean.getEnv))).compress
"""
reference_listing = """
declare_rulebook "Mill"
#eval IO.println (Lean.toJson (rulebook.scripts.map fun script =>
  (script.name, script.steps.map fun step => (step.actions.map Lean.toJson,step.thorough)))).compress
"""


def published():
    html = (book / "reglur.html").read_text(encoding="utf-8")
    data = json.loads(html.split('id="book">')[1].split("</script>")[0])
    for requirement, filename in [("scenarioShape", "Mill.lean"), ("diagnostic", "Invalid.lean.inc")]:
        [entry] = [e for e in data["catalog"] if e["id"] == "ReglurSpec.Recording." + requirement]
        [source] = re.findall(r"```lean\n(.*?)\n```", entry["description"], re.S)
        if source != (here / filename).read_text(encoding="utf-8").strip():
            raise ValueError(f"Republish {filename} before comparing")
        yield source


def compile_source(path, source, status):
    result = subprocess.run(
        [lean, "--json", "--stdin"], input=source, cwd=here,
        env=dict(os.environ, LEAN_PATH=str(path)), encoding="utf-8",
        capture_output=True, timeout=60,
    )
    if result.returncode != status:
        raise ValueError(f"{path}: {result.stderr}\n{result.stdout}")
    return [json.loads(line) for line in result.stdout.splitlines()]


def listing(path, source):
    adapter = reference_listing if path == reference else candidate_listing
    messages = compile_source(path, source.replace("end Mill", adapter + "end Mill"), 0)
    [listing] = [json.loads(m["data"]) for m in messages if m["severity"] == "information"]
    if path == reference:
        for _, steps in listing:
            for step in steps:
                [action] = step[0]
                step[0] = action if isinstance(action, str) else next(iter(action))
    return listing


def diagnostics(path, source):
    errors = [m for m in compile_source(path, source, 1) if m["severity"] == "error"]
    return sorted((m["pos"]["line"], m["pos"]["column"], m["data"]) for m in errors)


def compare(candidate):
    source, invalid = published()
    actual = listing(candidate, source)
    expected = listing(reference, source)
    if actual != expected:
        raise ValueError(f"Different recordings: {actual} vs {expected}")
    print(f"{len(actual)} titles and {sum(len(s) for _, s in actual)} step names and observation modes matched")

    for label, fragment in [
        ("published", invalid),
        ("changed inputs and source lines", "\n\n" + invalid.replace("grind 3", "grind 4")
         .replace("taken = 3", "taken = 4").replace(" = 6", " = 17")),
    ]:
        text = source.replace("end Mill", fragment + "\nend Mill")
        first = text.index(fragment)
        lines = [text.count("\n", 0, m.start()) + 1
                 for m in re.finditer(r"^@\[scenario\b", text, re.M) if m.start() >= first]
        actual = diagnostics(candidate, text)
        expected = diagnostics(reference, text)
        if not lines or [line for line, _, _ in actual] != lines:
            raise ValueError(f"Expected one error at each invalid declaration: {actual}")
        if actual != expected:
            raise ValueError(f"Different diagnostics: {actual} vs {expected}")
        print(f"{label}: {len(actual)} error locations and messages matched")


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        subprocess.run([lean, "Reglur.lean", "-o", Path(directory) / "Reglur.olean"],
                       env=dict(os.environ, LEAN_PATH=directory), cwd=here, check=True)
        compare(Path(directory))
