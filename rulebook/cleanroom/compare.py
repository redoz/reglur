"""Compile the published action blocks with two isolated Lean import paths."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
lean = shutil.which("lean") or Path.home() / ".elan/bin/lean"
reference = here.parents[1] / ".lake/build/lib/lean"


def compile_source(path, source, reject=False):
    result = subprocess.run(
        [lean, "--stdin"], cwd=here, env=dict(os.environ, LEAN_PATH=str(path)),
        input=source, encoding="utf-8", stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        timeout=60,
    )
    if reject:
        if result.returncode != 1 or "error" not in result.stdout:
            raise ValueError(f"{path}: expected a compiler diagnostic\n{result.stdout}")
        return
    if result.returncode:
        raise ValueError(f"{path}: {result.stdout}")
    return json.loads(result.stdout.splitlines()[-1])


def compare(candidate):
    html = (here.parent / "reglur.html").read_text(encoding="utf-8")
    book = json.loads(html.split('id="book">')[1].split("</script>")[0])
    sources = {}
    for name, count in [("Pantry", 252), ("Press", 480)]:
        [source] = [block for entry in book["catalog"]
                    for block in re.findall(r"```lean\n(.*?)\n```", entry.get("description", ""), re.S)
                    if f"namespace {name}\n" in block]
        if source != (here / f"{name}.lean").read_text(encoding="utf-8").strip():
            raise ValueError(f"Republish {name} before comparing")
        sources[name] = source
        script = source + "\n" + (here / f"{name}.lean.inc").read_text(encoding="utf-8")
        actual = compile_source(candidate, script)
        expected = compile_source(reference, script)
        if len(actual) != count or len(expected) != count:
            raise ValueError(f"{name}: incomplete comparison")
        for i, (left, right) in enumerate(zip(actual, expected)):
            if left != right:
                raise ValueError(f"{name} case {i}: {left} vs {right}")
        print(f"{name}: {count} responses, notice lists and final models matched")

    # Remove the guards so an unrelated missing name cannot cause rejection.
    block = sources["Press"].split("end rules")[0] + "end rules\nend Press\n"
    for bad in ["refuse .stopped if press.paused", "refuse .stopped\n    announce .low"]:
        invalid = block.replace("    refuse .stopped\n", f"    {bad}\n")
        for path in (candidate, reference):
            compile_source(path, invalid, reject=True)
    print("Both rejected a conditional ending and a step after refusal")


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        output = Path(directory) / "Reglur/Syntax.olean"
        output.parent.mkdir()
        subprocess.run([lean, "Reglur/Syntax.lean", "-o", output], cwd=here,
                       env=dict(os.environ, LEAN_PATH=directory), check=True)
        compare(directory)
