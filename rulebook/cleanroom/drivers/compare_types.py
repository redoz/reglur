"""Compile common consumers against two type generators, then exercise the wire codecs."""
from copy import deepcopy
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

from compare import csharp, here, lean, root, rust
from declarations import declarations
from methods import native, spelling


def published():
    html = (root / "rulebook/reglur.html").read_text(encoding="utf-8")
    book = json.loads(html.split('id="book">')[1].split("</script>")[0])
    for name, rule in [("Freight", "construction"), ("Studio", "choiceEncoding")]:
        [entry] = [e for e in book["catalog"] if e["id"] == "ReglurSpec.Protocol.Vocabulary." + rule]
        blocks = dict(re.findall(r"```(\w+)\n(.*?)\n```", entry["description"], re.S))
        for language, extension in [("lean", "lean"), ("csharp", "cs"), ("rust", "rs")]:
            if blocks[language] != (here / f"{name}.{extension}").read_text(encoding="utf-8").strip():
                raise ValueError(f"Republish {name}.{extension} before comparing")
        yield name, blocks["lean"]


def contract(name, source, *, path=root / ".lake/build/lib/lean"):
    source += f"""
#eval IO.println (Lean.toJson ({name}.rulebook.vocabulary.get!, {name}.samples)).compress
"""
    result = subprocess.run(
        [lean, "--stdin"], cwd=here, env=dict(os.environ, LEAN_PATH=str(path)),
        input=source, encoding="utf-8", capture_output=True, timeout=60,
    )
    if result.returncode:
        raise ValueError(result.stdout + result.stderr)
    text, samples = json.loads(result.stdout)
    return json.loads(text), samples


def independent(directory, name, file):
    (directory / "Data.csproj").write_text("""<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup>
    <TargetFramework>net11.0</TargetFramework>
    <Nullable>enable</Nullable>
    <TreatWarningsAsErrors>true</TreatWarningsAsErrors>
  </PropertyGroup>
</Project>""")
    cs = "using System.Collections.Generic;\nnamespace Sample.Rulebook;\n"
    cs += "\n".join(declarations(file, "csharp"))
    (directory / "Types.cs").write_text(cs, encoding="utf-8")
    shutil.copy(here / f"{name}.cs", directory)
    subprocess.run(["dotnet", "build", "--nologo", "-v:q", "-p:NuGetAudit=false"],
                   cwd=directory, check=True, timeout=90)
    rs = "pub mod sample {\n" + "\n".join(declarations(file, "rust")) + "\n}\n"
    rs += (here / f"{name}.rs").read_text(encoding="utf-8")
    (directory / "types.rs").write_text(rs, encoding="utf-8")
    subprocess.run(["rustc", "--edition=2021", "--crate-type=lib", "types.rs"],
                   cwd=directory, check=True, timeout=60)


def drivers(directory, name, file, *, echo=False):
    (directory / "sample.rulebook.json").write_text(json.dumps(file), encoding="utf-8")
    [action] = file["actions"]
    [parameter] = action["inputs"]
    ty = file["returned"]["ref"]
    if not echo:
        shutil.copy(here / f"{name}.cs", directory)
    result = "item" if echo else f"{name}.Copy(item)"
    (directory / "Program.cs").write_text(f"""using Sample.Rulebook;
return Driver.Serve(_ => new Session());
sealed class Session : Driver
{{
    protected override {ty} {spelling(action["name"], "csharp")}({native(parameter["type"], "csharp")} item)
    {{
        var result = {result};
        Announce(result);
        return result;
    }}
}}
""", encoding="utf-8")
    csharp(directory)
    rust(directory)
    (directory / "src").mkdir()
    consumer = f"use sample::{ty};" if echo else (here / f"{name}.rs").read_text(encoding="utf-8")
    (directory / "src/main.rs").write_text(consumer + f"""
struct Session(Vec<{ty}>);
impl sample::Driver for Session {{
    fn {spelling(action["name"], "rust")}(&mut self, item: {native(parameter["type"], "rust")}) -> {ty} {{
        let result = {"item" if echo else "copy(item)"};
        self.0.push(result.clone());
        result
    }}
    fn announced(&mut self) -> Vec<{ty}> {{ std::mem::take(&mut self.0) }}
}}
fn main() -> std::process::ExitCode {{ sample::serve(|_| Session(vec![])) }}
""", encoding="utf-8")
    subprocess.run(["cargo", "build", "--quiet", "--offline"], cwd=directory, check=True, timeout=90)
    return [["dotnet", "bin/Debug/net11.0/Sample.dll"],
            [directory / "target/debug" / ("sample.exe" if os.name == "nt" else "sample")]]


def exercise(directory, command, file, samples, invalid, *, inputs=None):
    hello = {"hello": {"fingerprint": file["fingerprint"], "protocol": 2}}
    start = {"start": {"scenario": "Copy", "run": "copy-1", "within": 5000}}
    action = file["actions"][0]["name"]

    def run(items):
        requests = [hello, start]
        for item in items:
            requests.append({"perform": {"action": {action: {"item": item}}, "thorough": True, "within": 5000}})
        wire = "".join(json.dumps(m) + "\n" for m in requests + ["stop"])
        p = subprocess.run(command, cwd=directory, input=wire, encoding="utf-8", capture_output=True, timeout=20)
        return p, [json.loads(line) for line in p.stdout.splitlines()]

    p, actual = run(samples if inputs is None else inputs)
    expected = [hello, "started"] + [{"performed": {"returned": item, "announced": [item], "sightings": []}}
                                     for item in samples]
    if p.returncode or expected != actual:
        raise ValueError(f"{command}: {p.stderr}\n{actual} vs {expected}")
    for bad in invalid:
        p, actual = run([bad])
        if p.returncode != 1 or not p.stderr.strip() or actual != [hello, "started"]:
            raise ValueError(f"{command}: invalid rejection for {bad}: exit {p.returncode}, {actual} {p.stderr}")


def malformed(name, values):
    if name == "Freight":
        yield "Pending"
        yield {"sent_back": {"reasons": [False]}}
        yield {"ticket": {"load": values[1]["ticket"]["load"]}}
        yield {"sent_back": {"reasons": []}, "pending": {}}
        yield {"pending": {}}
        yield {"pending": None}
    else:
        yield {**values[0], "type": "HighGloss"}
        yield {**values[0], "layers": [{"RGBColor": {"red_level": 1, "greenLevel": 2, "blueLevel": 3}}]}
        yield {**values[1], "offset": 2147483648}
        yield {k: v for k, v in values[1].items() if k != "offset"}


def invalid_definitions(directory, file):
    edits = [
        ("Missing", lambda t: t["Manifest"]["record"][0].update(type={"list": {"ref": "Missing"}})),
        ("Manifest", lambda t: t["Manifest"].update(choice=[])),
        ("Driver", lambda t: t.update(Driver={"record": []})),
        ('""', lambda t: t["Manifest"]["record"][0].update(name="")),
        ("route?", lambda t: t["Manifest"]["record"][0].update(name="route?")),
        ("ViaStops", lambda t: t["Manifest"]["record"][0].update(name="via_stops")),
        ("SentBack", lambda t: t["Ticket"]["choice"][0].update(name="sentBack")),
    ]
    for label, edit in edits:
        bad = deepcopy(file)
        edit(bad["types"])
        (directory / "sample.rulebook.json").write_text(json.dumps(bad), encoding="utf-8")
        for target, command in [("csharp", ["dotnet", "build", "--no-restore", "-v:q"]),
                                ("rust", ["cargo", "check", "--offline", "--lib"])]:
            try:
                list(declarations(bad, target))
            except ValueError:
                pass
            else:
                raise ValueError(f"{target} reader accepted {label}")
            result = subprocess.run(command, cwd=directory, capture_output=True, encoding="utf-8", timeout=90)
            output = result.stdout + result.stderr
            diagnostic = "REGLUR001" if target == "csharp" else "error:"
            detail = "via_stops" if target == "rust" and label == "ViaStops" else label
            if not result.returncode or diagnostic not in output or detail not in output:
                raise ValueError(f"{target} expected rejection for {label}\n{output}")
    print(f"Both generators and the independent reader rejected {len(edits)} invalid type definitions")


if __name__ == "__main__":
    for name, source in published():
        file, samples = contract(name, source)
        with TemporaryDirectory() as temp:
            independent(Path(temp), name, file)
        with TemporaryDirectory() as temp:
            directory = Path(temp)
            commands = drivers(directory, name, file)
            invalid = list(malformed(name, samples))
            for command in commands:
                exercise(directory, command, file, samples, invalid)
            print(f"{name}: both consumers compiled against both generators; "
                  f"{len(samples)} values matched and {len(invalid)} malformed inputs rejected per driver")
            if name == "Freight":
                invalid_definitions(directory, file)
