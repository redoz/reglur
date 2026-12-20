"""Feed fresh Lake vocabularies to the Roslyn generator and the independent reader."""
import json
import os
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
import subprocess

from compare_integration import root, run, here, lean, dotnet
from compare_naming import request
from csharp_reading import examples, lake
from csharp_generator import emit


def roslyn(cases):
    with TemporaryDirectory() as tmp:
        d = Path(tmp)
        project = (root / "dotnet/Reglur.Driver.Generator/Reglur.Driver.Generator.csproj").as_posix()
        (d / "Check.csproj").write_text(f"""<Project Sdk="Microsoft.NET.Sdk">
<PropertyGroup><TargetFramework>net11.0</TargetFramework><OutputType>Exe</OutputType>
<ImplicitUsings>enable</ImplicitUsings><Nullable>enable</Nullable></PropertyGroup>
<ItemGroup><ProjectReference Include="{project}" />
<PackageReference Include="Microsoft.CodeAnalysis.CSharp" Version="5.0.0" /></ItemGroup>
</Project>""")
        (d / "Program.cs").write_text("""
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.Text;
using System.Text.Json;
var type = System.Reflection.Assembly.Load("Reglur.Driver.Generator").GetTypes()
    .Single(t => typeof(IIncrementalGenerator).IsAssignableFrom(t));
var generator = ((IIncrementalGenerator)Activator.CreateInstance(type)!).AsSourceGenerator();
var compilation = CSharpCompilation.Create("Lake");
while (Console.ReadLine() is string line)
{
    var (root, files) = JsonSerializer.Deserialize<Project>(line)!;
    var result = CSharpGeneratorDriver.Create([generator], files, optionsProvider: new Options(root))
        .RunGenerators(compilation).GetRunResult();
    Console.WriteLine(JsonSerializer.Serialize(new {
        sources = result.GeneratedTrees.Length,
        errors = result.Diagnostics.Select(d => new { d.Id, severity=d.Severity.ToString(),
            location=d.Location.ToString(), message=d.GetMessage() })
    }));
}
record Project(string? Root, Book[] Files);
sealed class Book(string path, string? text) : AdditionalText
{
    public override string Path => path;
    public string? Text => text;
    public override SourceText? GetText(CancellationToken token = default) =>
        Text == null ? null : SourceText.From(Text);
}
sealed class Options(string? root) : Microsoft.CodeAnalysis.Diagnostics.AnalyzerConfigOptionsProvider
{
    public override Microsoft.CodeAnalysis.Diagnostics.AnalyzerConfigOptions GlobalOptions {get;} = new Root(root);
    public override Microsoft.CodeAnalysis.Diagnostics.AnalyzerConfigOptions GetOptions(SyntaxTree tree) => GlobalOptions;
    public override Microsoft.CodeAnalysis.Diagnostics.AnalyzerConfigOptions GetOptions(AdditionalText file) => GlobalOptions;
    private sealed class Root(string? name) : Microsoft.CodeAnalysis.Diagnostics.AnalyzerConfigOptions
    {
        public override bool TryGetValue(string key, out string value)
        {
            value = name ?? "";
            return key == "build_property.RootNamespace" && name != null;
        }
    }
}
""")
        code, log = run(d, "dotnet", "build", "--nologo", "-v:q", "-p:NuGetAudit=false")
        assert not code, log[:900]
        requests = [dict(Root=ns, Files=[dict(Path=p, Text=t) for p,t in files]) for _,ns,files,_,_ in cases]
        p = subprocess.run(["dotnet", "bin/Debug/net11.0/Check.dll"], cwd=d,
                           input="".join(json.dumps(request)+"\n" for request in requests),
                           capture_output=True, encoding="utf8", timeout=60)
        assert not p.returncode, p.stderr[:800]
        return list(map(json.loads, p.stdout.splitlines()))


BOOK = "east/Lake.rulebook.json"


def cases():
    corrected = {"array": "object", "nothing": "ok", "return": "announced", "scalar": "observers",
                 "definitions": "definitions", "method_type": "methods", "collision": "methods",
                 "method": "methods", "unreadable": "unreadable"}
    details = {"inputs": "name", "observer": "name", "definitions": "Depth", "scalar": "record",
               "method_type": "bad-action", "method": "Serve", "collision": "LoadBatch"}
    for label, text, guess in examples():
        stage = corrected.get(label, guess)
        yield label, "Sample", [(BOOK, text)], stage, details.get(label)
    yield "ignored", "bad-root", [("ignore.json", None)], "ignored", None
    yield "two", "bad-root", [(BOOK, None), ("west/Other.rulebook.json", "{")], "multiple", "one"
    yield "root", "bad-root", [(BOOK, None)], "root", "bad-root"
    for label, value in [("escape", r'"\q"'), ("control", '"a\nb"'), ("surrogate", r'"\uD800"'),
                         ("low", r'"\uDC00"'), ("zero", "01"), ("other_space", "\u00a01"),
                         ("fraction", "1e2"), ("trailing", "[] []"), ("sign", "--1"),
                         ("nest", "["*128+"0"+"]"*128), ("bad_hex", r'"\u 041"')]:
        text = json.dumps(lake())[:-1] + ',"extra":' + value + "}"
        yield label, "Sample", [(BOOK, text)], "json", None

    def fields(*names):
        return [dict(name=n,type="nat") for n in names]

    def action(name, *args):
        return dict(name=name,inputs=fields(*args))

    def record(*names):
        return dict(record=fields(*names))

    def case(name, *args):
        return dict(name=name,fields=fields(*args))

    def ref(name):
        return {"ref": name}

    obs = dict(name="read", view=ref("Depth"), shownAs="water", slow=True)
    valid = lake(types={"Depth":record("value")}, observers=[obs])
    missing = lake()
    del missing["announced"]
    for label, value, stage, detail in [
        ("implicit silence", missing, "ok", None),
        ("text", dict(valid,rulebook="A\nB",fingerprint="A\nB",observers=[dict(obs,shownAs="A\nB")]), "ok", None),
        ("bound", lake(extra=-(2**63)), "ok", None),
        ("depth", lake(extra=nested(127)), "ok", None),
        ("bad slow", dict(valid,observers=[dict(obs,slow="false")]), "observers", "slow"),
        ("missing view", lake(observers=[{"name":"poll"}]), "observers", "view"),
        ("choice view", dict(valid,types={"Depth":{"choice":[]}}), "recordView", "read"),
        ("missing record", lake(observers=[obs], returned=ref("Missing")), "reference", "Depth"),
        ("type order", lake(types={"Zed":{},"Area":{}}), "definitions", "Zed"),
        ("ref order", lake(types={"Zed":unknown("West"),"Area":unknown("East")}), "reference", "East"),
        ("input ref", lake(actions=[dict(name="run",inputs=unknown("North")["record"])],
                           types={"Area":unknown("East")}), "reference", "North"),
        ("bad type", lake(returned="bad",announced="bad"), "returned", "returned"),
        ("nested options", lake(returned={"option":{"option":"nat"}}), "returned", "adjacent"),
        ("empty input", lake(actions=[action("add","bad-key")]), "inputs", "bad-key"),
        ("repeated input", lake(actions=[action("add","x","x","bad-key")]), "inputs", "bad-key"),
        ("method before input", lake(actions=[action("add","bad-input"),action("bad-method")]), "methods", "bad-method"),
        ("type before input", lake(types={"Codec":record()},actions=[action("add","bad-input")]), "members", "Codec"),
        ("ordinal", lake(types={"Zed":record("bad-z"),"Area":record("bad-a")}), "members", "bad-a"),
        ("forward", lake(types={"A":unknown("Z-bad"),"B":record("bad-field"),"Z-bad":record()}), "members", "bad-field"),
        ("forward alone", lake(types={"A":unknown("Z-bad"),"Z-bad":record()}), "members", "Z-bad"),
        ("field", lake(types={"Area":record("area","bad-a")}), "members", "Area"),
        ("fields", lake(types={"Area":record("x","X","bad-name")}), "members", "bad-name"),
        ("cases", lake(types={"Area":{"choice":[case("x"),case("X"),case("bad-case")]}}), "members", "X"),
        ("suffix", lake(types={"Area":{"choice":[case("area","n"),case("areaCase")]}}), "members", "AreaCase"),
        ("reserved", lake(types={"Area":{"choice":[case("clone","n"),case("bad-case")]}}), "members", "bad-case"),
        ("escaped", lake(actions=[action("limit","class")]), "ok", None),
    ]:
        yield label, "Sample", [(BOOK, json.dumps(value))], stage, detail


def nested(n):
    value = 0
    for _ in range(n):
        value = [value]
    return value


def unknown(name):
    return dict(record=[dict(name="x",type={"list":{"ref":name}})])


def compare(case, report):
    label, ns, files, stage, detail = case
    source, errors = emit(ns, files)
    for result in [report, dict(sources=int(source is not None), errors=errors)]:
        assert result["sources"] == int(stage == "ok"), (label, result)
        if stage in ("ok", "ignored"):
            assert not result["errors"], (label, result)
            continue
        assert len(result["errors"]) == 1, (label, result)
        error = result["errors"][0]
        assert (error["Id"], error["severity"], error["location"]) == ("REGLUR001", "Error", "None"), error
        message = error["message"]
        assert "Lake.rulebook.json" in message and "east/" not in message, message
        reason = message.split("Lake.rulebook.json", 1)[1]
        if stage == "version":
            assert "reglur" in reason or "version" in reason, reason
        else:
            fragment = detail or {"unreadable":"read", "json":"JSON"}.get(stage, stage)
            assert fragment in reason, (label, fragment, reason)
    return source


def compile_pair(text, source):
    with TemporaryDirectory() as tmp:
        d = Path(tmp)
        (d / "Lake.rulebook.json").write_text(text, encoding="utf8")
        (d / "Program.cs").write_text("System.Console.WriteLine(Sample.Rulebook.Driver.Fingerprint);")
        status, log = dotnet(d, "Sample", ["Lake.rulebook.json"])
        assert not status, log[:800]
        other = d / "other"
        other.mkdir()
        for name in ["Host.cs","Codec.cs","Run.cs","ProbeLog.cs"]:
            shutil.copy(here / name, other)
        shutil.copy(d / "Program.cs", other)
        (other / "Generated.cs").write_text(source, encoding="utf8")
        (other / "Lake.csproj").write_text("""<Project Sdk="Microsoft.NET.Sdk"><PropertyGroup>
<TargetFramework>net11.0</TargetFramework><Nullable>enable</Nullable><OutputType>Exe</OutputType>
<DefineConstants>DRIVER</DefineConstants></PropertyGroup></Project>""")
        status, log = run(other, "dotnet", "build", "-v:q", "-p:NuGetAudit=false")
        assert not status, log[:900]
        for folder, name in [(d,"Basin"),(other,"Lake")]:
            status, log = run(folder, "dotnet", f"bin/Debug/net11.0/{name}.dll")
            assert not status and log == json.loads(text)["fingerprint"] + "\n", log


def decisions(inputs, independent):
    bases = [root / "rulebook/independent"] if independent else [root, root / "rulebook"]
    search = os.pathsep.join(str(base / ".lake/build/lib/lean") for base in bases)
    src = """import ReglurSpec.Vocabulary
open ReglurSpec.Protocol.Vocabulary
def reports := rules_for% [csharpDiagnostic]
def contents := rules_for% [csharpVocabulary]
def scopes := rules_for% [csharpScope]
def naming := rules_for% [csharpNaming]
#guard scopes.permits (.methods false, ["loadBatch","load_batch","bad-action"]) (some (.duplicate "LoadBatch"))
#guard scopes.permits (.methods false, ["serve","bad-action"]) (some (.reserved "Serve"))
#guard scopes.permits (.methods false, ["announce"]) none
#guard scopes.permits (.methods true, ["announce"]) (some (.reserved "Announce"))
#guard scopes.permits (.inputs, ["x","x","bad-key"]) (some (.invalid "bad-key"))
#guard scopes.permits (.fields "Depth", ["x","X","depth"]) (some (.reserved "Depth"))
#guard scopes.permits (.cases "Area" false, ["area","areaCase"]) (some (.duplicate "AreaCase"))
#guard scopes.permits (.cases "Area" true, ["x","X","bad-case"]) (some (.duplicate "X"))
set_option maxRecDepth 4096
"""
    order = ("unreadable json object version types definitions rulebook fingerprint actions "
             "returned announced observers reference recordView finite methods members inputs").split()
    for i, stage in enumerate(order):
        for later in order[i+1:]:
            src += (f'#guard reports.permits (⟨none,["{BOOK}"]⟩,[.{later},.{stage}]) '
                    f'(.error "Lake.rulebook.json" .{stage})\n')
    for label, ns, files, stage, detail in inputs:
        paths = json.dumps([p for p,t in files])
        project = f'⟨some {json.dumps(ns)},{paths}⟩'
        verdict = {"ok":".source","ignored":".ignored"}.get(stage,f'(.error "Lake.rulebook.json" .{stage})')
        issues = f"[.{stage}]" if stage in order else "[]"
        src += f"#guard reports.permits ({project},{issues}) {verdict}\n"
        if stage in ("ignored", "multiple", "root", "json", "unreadable"):
            continue
        issue = "none" if stage in ("ok","methods","members","inputs") else f"(some .{stage})"
        literal = json.dumps(files[0][1])
        src += f"#guard contents.permits (Lean.Json.parse {literal}).toOption.get! {issue}\n"
        if issue == "none":
            book = json.loads(files[0][1])
            book.setdefault("announced", None)
            kind = {"method":"reserved", "type before input":"reserved", "field":"reserved",
                    "collision":"duplicate", "cases":"duplicate", "suffix":"duplicate"}.get(label,"invalid")
            expected = "none" if stage == "ok" else f'(some (.{kind} "{detail}"))'
            src += f"#guard naming.permits {request(book)} {expected}\n"
    p = subprocess.run([lean,"--stdin"], cwd=here, input=src, env=dict(os.environ, LEAN_PATH=search),
                       capture_output=True, encoding="utf8", timeout=90)
    assert not p.returncode, (p.stdout + p.stderr)[:1200]
    return src.count("#guard")


if __name__ == "__main__":
    inputs = list(cases())
    compiled = 0
    for case, report in zip(inputs, roslyn(inputs), strict=True):
        source = compare(case, report)
        if source:
            compile_pair(case[2][0][1], source)
            compiled += 1
    counts = [decisions(inputs, independent) for independent in [False, True]]
    assert counts[0] == counts[1]
    print(f"Lake: {compiled} compiled pairs, {len(inputs)-compiled-1} first errors and one ignored project; "
          f"both compilers matched {counts[0]} executable decisions")
