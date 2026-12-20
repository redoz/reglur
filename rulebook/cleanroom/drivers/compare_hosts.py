"""Compare whole driver processes, including output before a rejected request."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory
from threading import Timer

from compare import here, root, vocabulary, csharp, rust
import hosts


def published():
    html = (root / "rulebook/reglur.html").read_text(encoding="utf8")
    catalog = json.loads(html.split('id="book">')[1].split("</script>")[0])["catalog"]
    blocks = {}
    for rule in ("dispatch", "observationOrder"):
        [entry] = [e for e in catalog if e["id"] == "ReglurSpec.Protocol." + rule]
        blocks.update(re.findall(r"```(\w+)\n(.*?)\n```", entry["description"], re.S))
    for language, extension in [("lean", "lean"), ("csharp", "cs"), ("rust", "rs")]:
        if blocks[language] != (here / f"Depot.{extension}").read_text(encoding="utf8").strip():
            raise ValueError(f"Republish Depot.{extension} before comparing")
    return vocabulary("Depot", blocks["lean"])


def conversations(file):
    hello = {"hello": {"protocol": 2, "fingerprint": file["fingerprint"]}}
    start = {"start": {"scenario": "Deliveries", "run": "one", "within": 5000}}
    fill = {"fill": {"quantity": 3}}
    receive = {"receive": {"labels": ["A", "B", "港"], "quantity": 4}}
    count = "countStock"

    def step(action, thorough=False, within=5000):
        return {"perform": {"action": action, "thorough": thorough, "within": within}}

    def group(*actions):
        return {"together": {"actions": actions, "thorough": True, "within": 5000}}

    yield "reset", [hello, start, step(fill), step(receive, True), step(count),
                    {"start": {**start["start"], "run": "two"}}, step(count, True), "stop"]
    yield "parallel", [hello, start, group(receive, {"receive": {"quantity": 7, "labels": []}}),
                       step(count), "stop"]
    yield "EOF", [hello, start, step(count)]
    yield "stop", ["stop", hello]
    yield "start first", [start, step(count), "stop"]
    yield "repeat hello", [hello, hello, "stop"]
    yield "wrong protocol", [{"hello": {"protocol": 1, "fingerprint": None}}, "stop"]
    yield "wrong fingerprint", [{"hello": {"protocol": 2, "fingerprint": "other"}}, "stop"]
    yield "empty hello", [{"hello": {}}, "stop"]
    yield "scalar hello", [{"hello": "hi"}, "stop"]
    yield "null hello", [{"hello": None}, "stop"]
    yield "mid-session hello", [hello, start, step(fill), hello, step(count), "stop"]
    yield "unknown fingerprint", [{"hello": {"protocol": 2, "fingerprint": None}}, "stop"]
    yield "before start", [hello, step(count)]
    for label, message in [
        ("start without limit", {"start": {"run": "two", "scenario": "Again"}}),
        ("negative start", {"start": {**start["start"], "within": -1}}),
        ("no run", {"start": {"scenario": "Again", "within": 10}}),
        ("no budget", {"perform": {"action": count, "thorough": False}}),
        ("no thorough", {"perform": {"action": count, "within": 5000}}),
        ("zero", step(count, within=0)),
        ("negative", step(count, within=-1)),
        ("fraction", step(count, within=1.5)),
        ("not boolean", step(count, thorough=1)),
        ("unknown", step("discard")),
        ("wrong key", step({"fill": {"Quantity": 3}})),
        ("empty group", group()),
        ("single group", group(count)),
        ("bad member", group(receive, {"fill": {}})),
        ("extra body field", {"perform": {**step(count)["perform"], "extension": [True]}}),
        ("null limit", step(count, within=None)),
        ("setup group", group(fill, fill)),
        ("two commands", {**step(count), **start}),
        ("extra key", {**step(count), "extra": True}),
        ("unknown command", "quit"),
    ]:
        yield label, [hello, start, step(receive), message, step(count), "stop"]


def run(directory, command, messages, *, interactive=False):
    if interactive:
        # Withhold the next request until we see a flushed reply.
        with subprocess.Popen(command, cwd=directory, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE, encoding="utf8") as p:
            timeout = Timer(10, p.kill)
            timeout.start()
            try:
                answers = []
                for message in messages:
                    p.stdin.write(json.dumps(message, ensure_ascii=False) + "\n")
                    p.stdin.flush()
                    if message != "stop":
                        answers.append(json.loads(p.stdout.readline()))
                p.wait()
                answers.extend(map(json.loads, p.stdout))
                return p.returncode, bool(p.stderr.read().strip()), answers
            finally:
                timeout.cancel()
                if p.poll() is None:
                    p.kill()
    data = "".join(json.dumps(m, ensure_ascii=False) + "\n" for m in messages)
    p = subprocess.run(command, cwd=directory, input=data, capture_output=True, encoding="utf8", timeout=10)
    return p.returncode, bool(p.stderr.strip()), list(map(json.loads, p.stdout.splitlines()))


def predictions(file):
    with TemporaryDirectory() as temp:
        d = Path(temp)
        for target, command in zip(("csharp", "rust"), hosts.build(d, file, here / "Depot"), strict=True):
            yield target, {label: run(d, command, messages, interactive=label == "reset")
                           for label, messages in conversations(file)}


def reference(d, file, name="Depot"):
    (d / "sample.rulebook.json").write_text(json.dumps(file))
    shutil.copy(here / f"{name}.cs", d / "Program.cs")
    csharp(d)
    rust(d)
    (d / "src").mkdir()
    session = (here / f"{name}.rs").read_text(encoding="utf8")
    (d / "src/main.rs").write_text("use sample::*;\n" + session, encoding="utf8")
    subprocess.run(["cargo", "build", "--offline", "--quiet"], cwd=d, check=True, timeout=90)
    return [["dotnet", "bin/Debug/net11.0/Sample.dll"],
            [d / "target/debug" / ("sample.exe" if os.name == "nt" else "sample")]]


if __name__ == "__main__":
    file = published()
    expected = list(predictions(file))
    failures = 0
    with TemporaryDirectory() as temp:
        d = Path(temp)
        for (target, results), command in zip(expected, reference(d, file), strict=True):
            for label, messages in conversations(file):
                actual = run(d, command, messages, interactive=label == "reset")
                if json.dumps(results[label], sort_keys=True) != json.dumps(actual, sort_keys=True):
                    failures += 1
                    print(target, label, "predicted", results[label][:2], "reference", actual[:2],
                          "replies", results[label][2], actual[2])
            print(target, len(results), "conversations")
    if failures:
        raise SystemExit(f"{failures} differences")
