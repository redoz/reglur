"""Use Depot's vocabulary with an instrumented Silo and compare real host messages."""
import json
import os
from copy import deepcopy
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from compare_hosts import here, root, published, run, hosts
from compare_integration import dotnet, codecgen, lean, run as command


def sources():
    html = (root / "rulebook/reglur.html").read_text(encoding="utf8")
    catalog = json.loads(html.split('id="book">')[1].split("</script>")[0])["catalog"]
    [entry] = [e for e in catalog if e["id"] == "ReglurSpec.Protocol.instrumented"]
    sut, driver = re.findall(r"```csharp\n(.*?)\n```", entry["description"], re.S)
    for name, source in [("Silo", sut), ("SiloDriver", driver)]:
        assert source == (here / f"{name}.cs").read_text(encoding="utf8").strip()
    return sut, driver


def scripts():
    start = {"start": {"run": "store", "scenario": "Delivery"}}
    hello = {"hello": {}}
    def receive(q):
        return {"receive": {"quantity": q, "labels": []}}

    def step(action, thorough=False):
        return {"perform": {"action": action, "thorough": thorough}}

    fill = step({"fill": {"quantity": 3}})
    count = step("countStock")
    group = {"together": {"actions": [receive(0), receive(2)], "thorough": True}}
    return {
        "delivery": [start, hello, fill, step(receive(2)), step(receive(2)), step(receive(0), True),
                     start, fill, count, count, "stop"],
        "group": [start, group, group, start, group, "stop"],
        "fresh": [start, count, step("countStock", True), "stop"],
    }


def build(d, file, independent, target, driver):
    (d / "Program.cs").write_text(driver, encoding="utf8")
    refs = f"""<ItemGroup>
    <ProjectReference Include="../Storage/Storage.csproj" ReglurSut="true" />
  </ItemGroup>
  <Import Project="{target.as_posix()}" />"""
    (d / "Directory.Build.targets").write_text(f"<Project>{refs}</Project>")
    if independent:
        data, cs, _, outputs = hosts.generate(file)
        return codecgen.build_csharp(d, data, driver=(cs, outputs))
    (d / "store.rulebook.json").write_text(json.dumps(file))
    code, log = dotnet(d, "Sample", ["store.rulebook.json"])
    assert not code, log[:900]
    return ["dotnet", "bin/Debug/net11.0/Basin.dll"]


def exercise(file, independent, target, extended):
    with TemporaryDirectory() as tmp:
        base = Path(tmp)
        sut, d = base / "Storage", base / "Host"
        sut.mkdir()
        d.mkdir()
        source, driver = sources()
        references = ""
        if extended:
            # A transitive dependency must stay plain. Two mapped document names
            # differ only by directory. One further document is generated.
            other = base / "Other"
            other.mkdir()
            (other / "Other.csproj").write_text('<Project Sdk="Microsoft.NET.Sdk"><PropertyGroup>'
                                               '<TargetFramework>net11.0</TargetFramework></PropertyGroup></Project>')
            (other / "Other.cs").write_text("public class Other { public static int Read(int n) => n; }")
            references = '<ItemGroup><ProjectReference Include="../Other/Other.csproj" /></ItemGroup>'
            source = source.replace("Count() => units;", """Count()
    {
#line 301 "north/Store.cs"
        units = Other.Read(units);
#line 301 "south/Store.cs"
        units = Other.Read(units);
#line 320 "ignore.G.CS"
        units = Other.Read(units);
#line 400 "path/港.cs"
        return units;
#line default
    }""")
        (sut / "Storage.csproj").write_text(f"""<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup><TargetFramework>net11.0</TargetFramework></PropertyGroup>
  {references}
</Project>""")
        (sut / "Silo.cs").write_text(source, encoding="utf8")
        exe = build(d, file, independent, target, driver)
        result = {}
        for mode in ["plain", "probes", "restored"]:
            if mode != "plain":
                args = ["-p:ReglurProbes=true"] if mode == "probes" else []
                if independent:
                    args.append("-p:DefineConstants=DRIVER")
                code, log = command(d, "dotnet", "build", "--no-restore", "-v:q", *args)
                assert not code, log[:900]
            for name, script in scripts().items():
                status, error, answers = run(d, exe, script)
                assert status == 0 and not error and len(answers) == len(script)-1, answers
                for answer in answers:
                    if not isinstance(answer, dict):
                        continue
                    body = next(iter(answer.values()))
                    if "reached" in body:
                        names = body["reached"]
                        assert mode == "probes" and names and len(names) == len(set(names)), answer
                        assert not any(n.lower().endswith(".g.cs") or n == "Other.cs"
                                       for n in (p.split(":")[0] for p in names)), names
                        names.sort()
                result[mode, name] = answers
        for name in scripts():
            assert result["plain", name] == result["restored", name]
            without_hits = deepcopy(result["probes", name])
            for answer in without_hits:
                if isinstance(answer, dict) and "hello" not in answer:
                    next(iter(answer.values())).pop("reached", None)
            assert without_hits == result["plain", name]
        if extended:
            hits = result["probes", "fresh"][1]["performed"]["reached"]
            assert "Store.cs:301:9" in hits and "港.cs:400:9" in hits, hits
        return result


def check_rules(reports, independent):
    bases = [root / "rulebook/independent"] if independent else [root, root / "rulebook"]
    search = os.pathsep.join(str(base / ".lake/build/lib/lean") for base in bases)
    src = """import ReglurSpec.Protocol
open ReglurSpec.Protocol
def builds := rules_for% [instrumented]
def locations := rules_for% [probeName]
def flags := rules_for% [probeHit]
def reports := rules_for% [probeReport]
def history := rules_for% [probeHistory]
#guard history.permits [⟨.start,[⟨"A",0,0⟩]⟩,⟨.failure,[]⟩] []
#guard history.permits [⟨.start,[⟨"A",0,0⟩]⟩,⟨.stop,[]⟩] []
#guard !history.permits [⟨.fixture,[⟨"A",0,0⟩]⟩,⟨.start,[]⟩,⟨.action,[⟨"A",0,0⟩]⟩]
  [some ["A:1:1"],some ["A:1:1"]]
#guard locations.permits ⟨"x/y\\\\Main.cs", 0, 3⟩ (some "Main.cs:1:4")
#guard locations.permits ⟨"x.g.CS", 0, 0⟩ none
#guard flags.permits ⟨1, 0, true, [⟨"A.cs", 2, 4⟩]⟩ (some "A.cs:3:5")
#guard flags.permits ⟨1, 1, true, [⟨"A.cs", 2, 4⟩]⟩ none
#guard flags.permits ⟨1, 0, false, [⟨"A.cs", 2, 4⟩]⟩ none
#guard !reports.permits ⟨[], []⟩ (some [])
#guard !reports.permits ⟨[], [⟨"A",0,0⟩]⟩ (some ["A:1:1","A:1:1"])
"""
    for bits in range(16):
        project = ",".join(json.dumps(bool(bits & (1 << n))) for n in range(4))
        src += f"#guard builds.permits ⟨{project}⟩ {json.dumps(bits == 15)}\n"
    # Executed spans in Silo.cs, including method entries and both branches.
    opened = [(7, 5), (7, 22)]
    shelf = [(18, 5), (18, 27)]
    audit = [(19, 5), (19, 27)]
    count = [(17, 5), (17, 27)]
    fill = [(8, 5), (8, 38)]
    positive = [(10, 5), (12, 13), (13, 9), (14, 9)]
    zero = [(10, 5), (12, 13), (12, 28)]
    group = positive + zero + shelf + audit
    intervals = {
        "delivery": [("start", opened), ("hello", []), ("fixture", fill + shelf),
                     ("action", positive + shelf), ("action", positive + shelf),
                     ("action", zero + shelf + audit), ("start", opened),
                     ("fixture", fill + shelf), ("action", count + shelf), ("action", count + shelf)],
        "group": [("start", opened), ("group", group), ("group", group), ("start", opened), ("group", group)],
        "fresh": [("start", opened), ("action", count + shelf), ("action", count + shelf + audit)],
    }
    for name, steps in intervals.items():
        events = []
        replies = [next(iter(a.values())).get("reached") for a in reports["probes", name]
                   if isinstance(a, dict) and "hello" not in a]
        for event, places in steps:
            spans = ",".join(f'⟨"Silo.cs",{line-1},{col-1}⟩' for line, col in places)
            events.append(f"⟨.{event},[{spans}]⟩")
        answers = ",".join(f"some {json.dumps(r)}" if r else "none" for r in replies)
        src += f"#guard history.permits [{','.join(events)}] [{answers}]\n"
    p = subprocess.run([lean, "--stdin"], input=src, cwd=here, env=dict(os.environ, LEAN_PATH=search),
                       capture_output=True, encoding="utf8", timeout=90)
    assert not p.returncode, (p.stdout + p.stderr)[:1200]
    return src.count("#guard")


if __name__ == "__main__":
    file = published()
    targets = [root / "dotnet/Reglur.Driver.Probes/Reglur.Probes.targets", here / "probes/Reglur.Probes.targets"]
    for extended in [False, True]:
        for independent in [False, True]:
            result = exercise(file, independent, targets[int(independent != extended)], extended)
            if not independent:
                reference = result
            else:
                assert result == reference, (result, reference)
            if not extended:
                decisions = check_rules(result, independent)
    print(f"Silo: both hosts and both instrumenters matched 36 conversations, "
          f"including crossed builds; {decisions} decisions matched in both compilers")
