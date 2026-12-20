"""Compare vocabulary-only predictions with generated C# and Rust driver interfaces."""
from html import unescape
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory
from xml.sax.saxutils import escape

from methods import methods

here = Path(__file__).resolve().parent
root = here.parents[2]
lean = shutil.which("lean") or Path.home() / ".elan/bin/lean"


def vocabulary(name, source, *, path=root / ".lake/build/lib/lean"):
    source += f"\n#eval IO.println {name}.rulebook.vocabulary.get!\n"
    result = subprocess.run(
        [lean, "--stdin"], cwd=here, env=dict(os.environ, LEAN_PATH=str(path)),
        input=source, encoding="utf-8", capture_output=True, timeout=60,
    )
    if result.returncode:
        raise ValueError(result.stdout + result.stderr)
    return json.loads(result.stdout)


def csharp(directory):
    projects = escape((root / "dotnet").as_posix())
    (directory / "Sample.csproj").write_text(f"""<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup>
    <TargetFramework>net11.0</TargetFramework>
    <OutputType Condition="Exists('Program.cs')">Exe</OutputType>
    <Nullable>enable</Nullable>
    <EmitCompilerGeneratedFiles>true</EmitCompilerGeneratedFiles>
  </PropertyGroup>
  <ItemGroup>
    <ProjectReference Include="{projects}/Reglur.Driver/Reglur.Driver.csproj" />
    <ProjectReference Include="{projects}/Reglur.Driver.Generator/Reglur.Driver.Generator.csproj"
                      OutputItemType="Analyzer" ReferenceOutputAssembly="false" />
    <AdditionalFiles Include="sample.rulebook.json" />
  </ItemGroup>
</Project>""", encoding="utf-8")
    subprocess.run(["dotnet", "build", "--nologo", "-v:q", "-p:NuGetAudit=false"],
                   cwd=directory, check=True, timeout=120)
    files = (directory / "obj").rglob("*.g.cs")
    return [line.strip().replace("global::Sample.Rulebook.", "").replace("global::System.Collections.Generic.", "")
            for file in files for line in file.read_text(encoding="utf-8").splitlines()
            if "abstract " in line and "(" in line]


def rust(directory):
    runtime = (root / "rust/reglur-driver").as_posix()
    (directory / "Cargo.toml").write_text(f"""[package]
name = "sample"
version = "0.1.0"
edition = "2021"
[lib]
path = "lib.rs"
[dependencies]
reglur-driver = {{ path = "{runtime}" }}
""", encoding="utf-8")
    (directory / "lib.rs").write_text('reglur_driver::rulebook!("sample.rulebook.json");\n')
    subprocess.run(["cargo", "doc", "--no-deps", "--offline", "--quiet"], cwd=directory,
                   check=True, timeout=120)
    page = (directory / "target/doc/sample/trait.Driver.html").read_text(encoding="utf-8")
    declaration = page.split('<pre class="rust item-decl">')[1].split("</pre>")[0]
    plain = unescape(re.sub("<[^>]+>", "", declaration))
    return [line.strip() for line in plain.splitlines() if line.strip().startswith("fn ") and line.endswith(";")]


def exchange(directory, fingerprint):
    subprocess.run(["cargo", "build", "--offline", "--quiet"], cwd=directory, check=True, timeout=120)
    hello = {"hello": {"fingerprint": fingerprint, "protocol": 2}}
    messages = [hello, {"start": {"scenario": "Read the rack", "run": "rack-1", "within": 5000}}]
    replies = [hello, "started"]
    for action, returned, scanned, notices in [
        ({"load_batch": {"size": 6}}, 6, 6, []),
        ("scan2DLabel", 6, 7, []),
        ({"readHTTPCode": {"parcelID": "PK-4", "useCache": False}}, 7, 7, ["PK-4"]),
        ({"readHTTPCode": {"parcelID": "PK-4", "useCache": True}}, 7, 7, []),
    ]:
        messages.append({"perform": {"action": action, "thorough": True, "within": 5000}})
        replies.append({"performed": {"returned": returned, "announced": notices,
                                       "sightings": [{"observer": "second rack", "view": {"scanned": scanned}}]}})
    wire = "".join(json.dumps(m) + "\n" for m in messages + ["stop"])
    for command in [["dotnet", "bin/Debug/net11.0/Sample.dll"],
                    [directory / "target/debug" / ("sample.exe" if os.name == "nt" else "sample")]]:
        result = subprocess.run(command, cwd=directory, input=wire, encoding="utf-8",
                                capture_output=True, timeout=30)
        if result.returncode or [json.loads(line) for line in result.stdout.splitlines()] != replies:
            raise ValueError(f"{command}: {result.stderr}\n{result.stdout}")
        malformed = {"perform": {"action": {"scan2DLabel": None}, "thorough": True, "within": 5000}}
        bad = "".join(json.dumps(m) + "\n" for m in [*messages[:2], malformed, "stop"])
        rejected = subprocess.run(command, cwd=directory, input=bad, encoding="utf-8",
                                  capture_output=True, timeout=30)
        if not rejected.returncode or [json.loads(line) for line in rejected.stdout.splitlines()] != replies[:2]:
            raise ValueError(f"{command}: expected a string for an action with no inputs")
    print("Both drivers: greeting, fixture, actions, input keys, notices and observer display name matched")


def sources():
    html = (root / "rulebook/reglur.html").read_text(encoding="utf-8")
    book = json.loads(html.split('id="book">')[1].split("</script>")[0])
    [entry] = [e for e in book["catalog"] if e["id"] == "ReglurSpec.Protocol.Vocabulary.driverNames"]
    for name, source in zip(("Parcel", "Archive"), re.findall(r"```lean\n(.*?)\n```", entry["description"], re.S),
                            strict=True):
        if source != (here / f"{name}.lean").read_text(encoding="utf-8").strip():
            raise ValueError(f"Republish {name} before comparing")
        yield name, source


def collision(directory, source):
    # A fixture and an action with distinct wire keys would share a native method.
    file = vocabulary("Parcel", source.replace("scan2DLabel", "loadBatch"))
    (directory / "sample.rulebook.json").write_text(json.dumps(file), encoding="utf-8")
    for command, method in [
        (["dotnet", "build", "--no-restore", "-v:q"], "LoadBatch"),
        (["cargo", "check", "--offline", "--lib"], "load_batch"),
    ]:
        result = subprocess.run(command, cwd=directory, capture_output=True, encoding="utf-8", timeout=90)
        diagnostic = result.stdout + result.stderr
        if not result.returncode or not all(n in diagnostic for n in ("loadBatch", "load_batch", method)):
            raise ValueError(f"{command}: expected a method collision\n{diagnostic}")
    print("Both generators rejected loadBatch and load_batch in the same driver")


if __name__ == "__main__":
    for name, source in sources():
        file = vocabulary(name, source)
        with TemporaryDirectory() as temp:
            directory = Path(temp)
            (directory / "sample.rulebook.json").write_text(json.dumps(file), encoding="utf-8")
            if name == "Parcel":
                shutil.copy(here / "Parcel.cs", directory / "Program.cs")
                (directory / "src").mkdir()
                shutil.copy(here / "Parcel.rs", directory / "src/main.rs")
            for generate in (csharp, rust):
                predicted = list(methods(file, generate.__name__))
                generated = generate(directory)
                if generated != predicted:
                    raise ValueError(f"{name} {generate.__name__}: {generated} vs {predicted}")
                print(name, generate.__name__, len(predicted), "method declarations matched")
            if name == "Parcel":
                exchange(directory, file["fingerprint"])
                collision(directory, source)
