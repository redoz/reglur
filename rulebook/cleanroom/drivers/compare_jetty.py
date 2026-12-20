"""Separate identifier conversion from native compilation and exercise the full wire keys."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

from compare_csharp import emit, roslyn
from compare_integration import cargo, conversation, dotnet, here, independent_runtime, lean, root, run
from jetty_reading import spellings


book = "Jetty.rulebook.json"


def names():
    for label, key in spellings():
        cs = "AB" if label == "contract" else key[0].upper() + key[1:]
        rs = "a_b" * 400 if label == "expand" else key
        yield key, cs, rs


def vocabulary(oversize):
    n = int(oversize)
    actions = [dict(name=key, inputs=[]) for key, cs, _ in names()
               if oversize or len(cs.encode()) <= 1023]
    actions.append(dict(name="measure", inputs=[dict(name="i" * (1023+n), type="nat")]))
    field = dict(name="p" * (1006+n), type="nat")
    types = {
        "T" * (1007+n): {"record": []},
        "Gauge": {"record": [field]},
        "Mode": {"choice": [dict(name="e" * (1023+n), fields=[])]},
        "Reading": {"choice": [dict(name="m" * (1023+n), fields=[field])]},
    }
    return dict(reglur=1, rulebook="Jetty", fingerprint="jetty", returned="nat",
                announced=None, types=types, actions=actions, observers=[])


def exchange(d, cmd, file):
    requests = [{"start": {"run": "j", "scenario": "Jetty"}}]
    answers = ["started"]
    for i, action in enumerate(file["actions"]):
        key = action["name"]
        if action["inputs"]:
            key = {key: {action["inputs"][0]["name"]: 73}}
            i = 73
        requests.append({"perform": {"action": key, "thorough": True}})
        answers.append({"performed": {"returned": i, "announced": [], "sightings": []}})
    actual = conversation(d, cmd, requests + ["stop"])
    assert actual == (0, False, answers), actual
    return len(answers) - 1


def rust(independent):
    file = vocabulary(True)
    with TemporaryDirectory() as tmp:
        d = Path(tmp)
        cargo(d, independent_runtime(d) if independent else root / "rust/reglur-driver")
        (d / book).write_text(json.dumps(file))
        methods = [f"fn {name}(&mut self) -> u32 {{ {i} }}" for i, (_, _, name) in enumerate(names())]
        (d / "src/main.rs").write_text(f"""
reglur_driver::rulebook!("{book}");
struct GaugeReader;
impl Driver for GaugeReader {{
    {" ".join(methods)}
    fn measure(&mut self, value: u32) -> u32 {{ value }}
}}
fn main() -> std::process::ExitCode {{ serve(|_| GaugeReader) }}
""", encoding="utf8")
        code, log = run(d, "cargo", "build", "--offline", "--quiet")
        assert not code, log[:900]
        return exchange(d, [d / "target/debug" / ("river.exe" if os.name == "nt" else "river")], file)


def csharp(independent, oversize):
    file = vocabulary(oversize)
    text = json.dumps(file)
    with TemporaryDirectory() as tmp:
        d = Path(tmp)
        (d / book).write_text(text)
        program = "System.Console.WriteLine(1);"
        if not oversize:
            short = [cs for _, cs, _ in names() if len(cs.encode()) <= 1023]
            methods = [f"protected override int {cs}() => {i};" for i, cs in enumerate(short)]
            program = f"""using Sample.Rulebook;
internal sealed class GaugeReader : Driver {{
    {" ".join(methods)}
    protected override int Measure(int value) => value;
    public static int Main() => Serve(_ => new GaugeReader());
}}"""
        (d / "Program.cs").write_text(program, encoding="utf8")
        if independent:
            source, errors = emit("Sample", [(book, text)])
            assert source and not errors, errors
            for name in ("Host.cs", "Codec.cs", "Run.cs", "ProbeLog.cs"):
                shutil.copy(here / name, d)
            (d / "Generated.cs").write_text(source, encoding="utf8")
            (d / "Basin.csproj").write_text("""<Project Sdk="Microsoft.NET.Sdk"><PropertyGroup>
<TargetFramework>net11.0</TargetFramework><Nullable>enable</Nullable><OutputType>Exe</OutputType>
<DefineConstants>DRIVER</DefineConstants></PropertyGroup></Project>""")
            code, log = run(d, "dotnet", "build", "-v:q", "-p:NuGetAudit=false")
        else:
            code, log = dotnet(d, "Sample", [book])
        if not oversize:
            assert not code, log[:900]
            return exchange(d, ["dotnet", "bin/Debug/net11.0/Basin.dll"], file)
        assert code and set(re.findall(r"error (\w+):", log)) == {"CS7013"}, log[:900]
        rejected = set(re.findall(r"CS7013: Name '([^']+)'", log))
        expected = {cs for _, cs, _ in names() if len(cs.encode()) > 1023}
        expected.update(["Sample.Rulebook." + "T"*1008, "i"*1024, "E"+"e"*1023,
                         "M"+"m"*1023, "<P"+"p"*1006+">k__BackingField"])
        assert rejected == expected, [(s[:20], len(s)) for s in rejected ^ expected]
        return len(rejected)


def decisions(independent):
    bases = [root / "rulebook/independent"] if independent else [root, root / "rulebook"]
    search = os.pathsep.join(str(base / ".lake/build/lib/lean") for base in bases)
    src = """import ReglurSpec.Vocabulary
open ReglurSpec.Protocol.Vocabulary
def spell := rules_for% [generatorSpelling]
def fits := rules_for% [metadataLength]
"""
    checks = []
    for key, cs, rs in names():
        for target, native in [("csharp", cs), ("rust", rs)]:
            checks.append(f'spell.permits ⟨.{target},.method,"{key}"⟩ (some ("{native}","{key}"))')
        checks.append(f'fits.permits ⟨.method,"{cs}","Sample.Rulebook"⟩ {json.dumps(len(cs.encode()) <= 1023)}')
    for role, limit in [("field", 1006), ("typeName", 1007), ("variant", 1023), ("input", 1023)]:
        for n in (limit-1, limit, limit+1):
            checks.append(f'fits.permits ⟨.{role},"{"D"*n}","@Sample.Rulebook"⟩ {json.dumps(n <= limit)}')
    src += '#eval IO.println (Lean.toJson ([' + ",\n".join(checks) + '] : List Bool)).compress\n'
    p = subprocess.run([lean, "--stdin"], input=src, cwd=here, env=dict(os.environ, LEAN_PATH=search),
                       capture_output=True, encoding="utf8", timeout=90)
    assert not p.returncode, (p.stdout + p.stderr)[:900]
    results = json.loads(p.stdout.splitlines()[-1])
    assert all(results), [i for i, result in enumerate(results) if not result]
    return len(checks)


if __name__ == "__main__":
    files = [(book, json.dumps(vocabulary(True)))]
    [report] = roslyn([("Jetty", "Sample", files, None, None)])
    assert report == {"sources": 1, "errors": []}, report
    with ThreadPoolExecutor(2) as pool:
        rust_runs = list(pool.map(rust, [False, True]))
        for independent in (False, True):
            sent = csharp(independent, False)
            rejected = csharp(independent, True)
        counts = list(pool.map(decisions, [False, True]))
    print(f"Jetty: each C# build matched {rejected} oversized metadata names and {sent} wire calls; "
          f"Rust wire calls {rust_runs}; executable decisions {counts}")
