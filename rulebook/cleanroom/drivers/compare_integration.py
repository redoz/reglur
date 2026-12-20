"""Build callers outside the generated namespace and Rust module."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from compare import here, root, lean, vocabulary
from compare_hosts import run as conversation
import codecgen
import hosts
import integration


def run(d, *cmd):
    env = dict(os.environ, READER_PYTHON=sys.executable, READER_SOURCE=str(here / "hosts.py"))
    p = subprocess.run(cmd, cwd=d, capture_output=True, encoding="utf8", timeout=120, env=env)
    return p.returncode, p.stdout + p.stderr


def dotnet(d, root_name, files, *, visible=True):
    projects = (root / "dotnet").as_posix()
    prop = "" if root_name is None else f"<RootNamespace>{root_name}</RootNamespace>"
    if not visible:
        prop += "<GenerateMSBuildEditorConfigFile>false</GenerateMSBuildEditorConfigFile>"
    (d / "Basin.csproj").write_text(f"""<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup>
    <TargetFramework>net11.0</TargetFramework>
    <OutputType>Exe</OutputType>
    <Nullable>enable</Nullable>
    <EmitCompilerGeneratedFiles>true</EmitCompilerGeneratedFiles>
    {prop}
  </PropertyGroup>
  <ItemGroup>
    <ProjectReference Include="{projects}/Reglur.Driver/Reglur.Driver.csproj" />
    <ProjectReference Include="{projects}/Reglur.Driver.Generator/Reglur.Driver.Generator.csproj"
                      OutputItemType="Analyzer" ReferenceOutputAssembly="false" />
    <AdditionalFiles Include="{';'.join(files)}" />
  </ItemGroup>
</Project>""", encoding="utf8")
    return run(d, "dotnet", "build", "--nologo", "-v:q", "-p:NuGetAudit=false")


def independent_runtime(d):
    runtime = d / "runtime"
    macros = runtime / "macros"
    macros.mkdir(parents=True)
    (macros / "Cargo.toml").write_text("""[package]
name = "reader"
version = "0.1.0"
edition = "2021"
[lib]
proc-macro = true
path = "rulebook.rs"
""")
    (macros / "rulebook.rs").write_bytes((here / "rulebook.rs").read_bytes())
    (runtime / "Cargo.toml").write_text("""[package]
name = "reglur-driver"
version = "0.1.0"
edition = "2021"
[lib]
path = "lib.rs"
[dependencies]
reader = { path = "macros" }
""")
    source = codecgen.runtime_source()
    (runtime / "lib.rs").write_text(source + "\npub use reader::rulebook;\n", encoding="utf8")
    return runtime


def cargo(d, runtime):
    (d / "Cargo.toml").write_text(f"""[package]
name = "river"
version = "0.1.0"
edition = "2021"
[dependencies]
reglur-driver = {{ path = "{runtime.as_posix()}" }}
""", encoding="utf8")
    (d / "src").mkdir()


def exchange(d, cmd, fingerprint):
    hello = {"hello": {"fingerprint": fingerprint, "protocol": 2}}
    messages = [hello, {"start": {"run": "river-1", "scenario": "Flood"}},
                {"perform": {"action": {"setGate": {"gate": "openGate"}}, "thorough": True}}, "stop"]
    expected = [hello, "started", {"performed": {"returned": {"gate": "openGate", "level": 7},
                                               "announced": [], "sightings": []}}]
    actual = conversation(d, cmd, messages)
    if actual != (0, False, expected):
        raise ValueError((cmd, actual))


BOOK = "water.rulebook.json"
PROJECTS = [
    ("North.Water", [BOOK]), (None, [BOOK]), ("", [BOOK]), ("North.Rulebook", [BOOK]),
    ("North.@class", [BOOK]), ("Þing.港", ["Weir.RULEBOOK.JSON", "noise.json"]),
    ("North.class", [BOOK]), ("North-Water", [BOOK]), ("South..Bay", [BOOK]),
    ("1North", [BOOK]), ("North", [BOOK, "second.rulebook.json"]),
    ("North", ["water.rulebook.json.txt"]),
]


def decision(root_name, files):
    try:
        return integration.namespace(root_name, files)
    except ValueError:
        return False


def csharp(file, source):
    settings = [(prop, files, True) for prop, files in PROJECTS] + [("Hidden", [BOOK], False)]
    for prop, files, visible in settings:
        effective = ("Basin" if prop is None else prop) if visible else None
        ns = decision(effective, files)
        with TemporaryDirectory() as tmp:
            d = Path(tmp)
            for name in files:
                (d / name).write_text(json.dumps(file) if name.lower().endswith(".rulebook.json") else "ignore")
            program = source.replace("North.Water.Rulebook", ns) if ns else "System.Console.WriteLine(0);"
            if ns and prop != "North.Water":
                program = program.replace('run.Scenario == "Flood"', 'run.Scenario == "Flood" && '
                                          '!typeof(Driver).IsPublic && !typeof(Gate).IsPublic && '
                                          '!typeof(Reading).IsPublic')
            (d / "Program.cs").write_text(program, encoding="utf8")
            status, log = dotnet(d, prop, files, visible=visible)
            if ns is False:
                if not status or "REGLUR001" not in log or "CS8785" in log:
                    raise ValueError((prop, files, log[:600]))
                continue
            if status:
                raise ValueError((prop, files, log[:600]))
            if ns is None:
                assert not any("class Driver" in path.read_text(encoding="utf-8-sig")
                               for path in (d / "obj").rglob("*.g.cs"))
                continue
            exchange(d, ["dotnet", "bin/Debug/net11.0/Basin.dll"], file["fingerprint"])
            other = d / "independent"
            other.mkdir()
            (other / "Program.cs").write_text(program, encoding="utf8")
            data, cs, _, outputs = hosts.generate(file)
            cmd = codecgen.build_csharp(other, data, driver=(cs, outputs), namespace=ns)
            exchange(other, cmd, file["fingerprint"])
    print(f"C#: {len(settings)} project selections matched; all generated drivers exchanged Weir messages")


DIRECT = r"""
struct Probe;
impl Driver for Probe {
    fn limit(&mut self, time: Option<std::time::Duration>) {
        assert_eq!(time.unwrap().as_millis(), 19);
        LIMITS.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
    }
    fn set_gate(&mut self, _: Gate) -> Reading { panic!("dispatched invalid action") }
    fn announced(&mut self) -> Vec<String> { panic!("drained notices") }
}
static LIMITS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
fn rejected() {
    let mut probe = session(Probe);
    for text in [r#""unknown""#, r#"{"setGate":{}}"#, r#"{"setGate":{"gate":"invalid"}}"#] {
        let value = Json::parse(text).unwrap();
        assert!(probe.perform(&value, true, Some(std::time::Duration::from_millis(19))).is_err());
    }
    assert_eq!(LIMITS.load(std::sync::atomic::Ordering::SeqCst), 3);
}
"""


def rust(file, module, source, candidate):
    with TemporaryDirectory() as tmp:
        d = Path(tmp)
        runtime = independent_runtime(d) if candidate else root / "rust/reglur-driver"
        cargo(d, runtime)
        book = d / BOOK
        book.write_text(json.dumps(file))
        main = d / "src/main.rs"
        lib = d / "src/lib.rs"
        main.write_text(source)
        lib.write_text(module)
        binary = d / "target/debug" / ("river.exe" if os.name == "nt" else "river")

        def build(expected=None):
            status, log = run(d, "cargo", "build", "--offline", "--quiet")
            if (not expected and status) or (expected and (not status or expected not in log)):
                raise ValueError((candidate, expected, log[:900]))

        build()
        exchange(d, [binary], file["fingerprint"])
        book.write_text(json.dumps({**file, "fingerprint": "revision-2"}))
        build()
        exchange(d, [binary], "revision-2")
        for item in ["Run", "Session", "Json", "Performed", "Sighting", "Call"]:
            main.write_text(source + f"\nuse river::north::{item} as Unexpected;")
            build("unresolved import")
        main.write_text(source)
        lib.write_text(module.replace("pub mod", "mod"))
        build("private")
        other = d / "specs" / "alternate.json"
        other.parent.mkdir()
        other.write_text(json.dumps({**file, "fingerprint": "south"}))
        south = module.replace("north", "south").replace(f'"{BOOK}"', 'r#"specs/alternate.json"#')
        lib.write_text(module + "\n" + south)
        main.write_text(source.replace("river::north", "river::south").replace(
            "let action =", "rejected();\n    let action =") + DIRECT)
        build()
        exchange(d, [binary], "south")
        main.write_text(source.replace("river::north", "river"))
        lib.write_text(module.split("{", 1)[1].rsplit("}", 1)[0])
        build()
        exchange(d, [binary], "revision-2")
        # A vocabulary may declare its own types with runtime names.
        runtime_names = ["Run", "Json", "Session", "Performed", "Sighting"]
        types = {**file["types"], **{n: {"record": [{"name": "id", "type": "nat"}]} for n in runtime_names}}
        book.write_text(json.dumps({**file, "types": types}))
        main.write_text(source.replace("river::north", "river") + "\nfn names() {\n" +
                        "".join(f"let _ = river::{n} {{ id: 1 }};\n" for n in runtime_names) + "}\n")
        build()
        exchange(d, [binary], file["fingerprint"])
    print(f"Rust {'independent' if candidate else 'reference'}: root, public and sibling modules, "
          "file change, direct errors, runtime names, private parent and six absent imports matched")


def check_rules(file):
    checks = []
    for name, files in [*PROJECTS, (None, []), ("North.", [BOOK]), ("@namespace", [BOOK])]:
        result = decision(name, files)
        root_name = "none" if name is None else f"(some {json.dumps(name, ensure_ascii=False)})"
        selection = f'(.generated "{result}")' if result else ".none" if result is None else ".invalid"
        checks.append(f"example : driverNamespace ⟨{root_name}, {json.dumps(files)}⟩ {selection} := "
                      "by unfold driverNamespace; native_decide")
    for path in [[], ["river"], ["river", "north"], ["river", "north", "locks"]]:
        names = sorted(integration.exports(file))
        for items in [names, names + ["Run"], *[names[:i] + names[i+1:] for i in range(len(names))]]:
            paths = ["::".join(path + [item]) for item in items]
            assertion = "" if names == items else "¬ "
            checks.append(f"example : {assertion}moduleExports ⟨{json.dumps(path)}, "
                          f"{json.dumps(list(file['types']))}⟩ {json.dumps(paths)} := "
                          "by unfold moduleExports; native_decide")
        for visible in [True, False]:
            for name in [*names, "Run", "Json", "Session"]:
                requested = "::".join(path + [name])
                expected = visible and name in names
                checks.append(f"example : directImport ⟨⟨{json.dumps(path)}, {json.dumps(list(file['types']))}⟩, "
                              f'{json.dumps(visible)}, "{requested}"⟩ {json.dumps(expected)} := '
                              "by unfold directImport; native_decide")
    for limit in ["none", "(some 0)", "(some 19)"]:
        for valid in [True, False]:
            calls = f"[.limit {limit}" + (", .dispatch]" if valid else "]")
            checks.append(f"example : sessionCalls ⟨{limit}, {json.dumps(valid)}⟩ {calls} := "
                          "by unfold sessionCalls; decide")
    src = ("import ReglurSpec.Vocabulary\nimport ReglurSpec.Protocol\n"
           "open ReglurSpec.Protocol ReglurSpec.Protocol.Vocabulary\n" + "\n".join(checks))
    search = os.pathsep.join(str(base / ".lake/build/lib/lean") for base in [root, root / "rulebook"])
    p = subprocess.run([lean, "--stdin"], input=src, cwd=here, env=dict(os.environ, LEAN_PATH=search),
                       capture_output=True, encoding="utf8", timeout=90)
    if p.returncode:
        raise ValueError((p.stdout + p.stderr)[:700])
    print(f"Weir: {len(checks)} executable namespace and export decisions matched")


def published():
    html = (root / "rulebook/reglur.html").read_text(encoding="utf8")
    catalog = json.loads(html.split('id="book">')[1].split("</script>")[0])["catalog"]
    def blocks(name):
        [e] = [e for e in catalog if e["id"] == "ReglurSpec.Protocol.Vocabulary." + name]
        return re.findall(r"```\w+\n(.*?)\n```", e["description"], re.S)
    lean_src, cs = blocks("driverNamespace")
    module, rs = blocks("moduleExports")
    for src, ext in [(lean_src, "lean"), (cs, "cs"), (rs, "rs")]:
        assert src == (here / f"Weir.{ext}").read_text(encoding="utf8").strip()
    file = vocabulary("Weir", lean_src)
    assert file == vocabulary("Weir", lean_src, path=root / "rulebook/independent/.lake/build/lib/lean")
    return file, cs, module, rs


if __name__ == "__main__":
    file, cs, module, rs = published()
    with ThreadPoolExecutor(4) as pool:
        jobs = [pool.submit(check_rules, file), pool.submit(csharp, file, cs),
                *(pool.submit(rust, file, module, rs, candidate) for candidate in [True, False])]
        for job in jobs:
            job.result()
