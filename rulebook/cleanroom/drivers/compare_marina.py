"""Compile the published harbour example, then cross both runners with all four hosts."""
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from compare import csharp, here, lean, root, rust, vocabulary
from compare_hosts import reference, run
import hosts
from marina_reading import predictions


paths = [root / ".lake/build/lib/lean", root / "rulebook/independent/.lake/build/lib/lean"]
cases = [("", "Jo-"), ("r", "Jo-r-r"), ("r", "Jo-R"), ("é", "Jo-é"), ("港", "-港")]


def published():
    html = (root / "rulebook/reglur.html").read_text(encoding="utf8")
    catalog = json.loads(html.split('id="book">')[1].split("</script>")[0])["catalog"]
    [entry] = [e for e in catalog if e["id"] == "ReglurSpec.Protocol.Vocabulary.driverIdentity"]
    blocks = dict(re.findall(r"```(\w+)\n(.*?)\n```", entry["description"], re.S))
    for language, extension in [("lean", "lean"), ("csharp", "cs"), ("rust", "rs")]:
        assert blocks[language] == (here / f"Marina.{extension}").read_text(encoding="utf8").strip()
    return blocks["lean"]


def schemas(source):
    files = [vocabulary("Marina", source, path=p) for p in paths]
    assert files[0] == files[1]
    file = files[0]
    assert file["returned"] == {"option": {"handle": "berth"}}
    assert file["announced"] == "string"
    assert [a["inputs"][0]["type"] for a in file["actions"]] == ["string", {"handle": "berth"}, "string"]
    computed = source.replace('OwnName "sailor"', 'OwnName ("sail" ++ "or")')
    for path in paths:
        assert vocabulary("Marina", computed, path=path) == file
    for expr, expected in [('""', ""), ('(if true then "A" else "B")', "A"),
                           ('("ber" ++ "th")', None)]:
        variant = source.replace("Handle berthKind", "Handle " + expr)
        errors = []
        for path in paths:
            try:
                v = vocabulary("Marina", variant, path=path)
                assert expected is not None and v["returned"] == {"option": {"handle": expected}}
            except ValueError as ex:
                errors.append(str(ex).splitlines()[0])
        if expected is None:
            assert len(errors) == 2 and errors[0] == errors[1] and "kind of a handle" in errors[0], errors
        else:
            assert not errors, errors
    return file


def decisions(path):
    search = str(path)
    if path == paths[0]:
        search += os.pathsep + str(root / "rulebook/.lake/build/lib/lean")
    source = """import ReglurSpec.Vocabulary
open Lean ReglurSpec.Protocol.Vocabulary
def shapes := rules_for% [identityShape]
def argsFor := rules_for% [driverIdentity]
def names := rules_for% [runText]
def kinds : List IdentityKind := [.ownName, .handle none, .handle (some ""), .handle (some "berth")]
def options : List (Option Json) := [some (.str "string"), none,
  some (Json.mkObj [("handle", .str "")]), some (Json.mkObj [("handle", .str "berth")])]
#eval IO.println (toJson (kinds.flatMap fun k => options.map (shapes.permits k))).compress
#eval IO.println (toJson ([Target.csharp,.rust].flatMap fun t =>
  [Json.str "?berth-7",.null,.num 1,.obj {}].flatMap fun v =>
    [none,some ("string","?berth-7"),some ("String","?berth-7")].map
      (argsFor.permits ⟨t,v⟩))).compress
"""
    for run_id, text in cases:
        suffix = "-" + run_id
        source += f'#guard names.permits ⟨"{run_id}","{text}"⟩ ("{text+suffix}","{text.removesuffix(suffix)}")\n'
    p = subprocess.run([lean, "--stdin"], cwd=here, env=dict(os.environ, LEAN_PATH=search),
                       input=source, encoding="utf8", capture_output=True, timeout=60)
    assert p.returncode == 0, p.stdout + p.stderr
    shapes, args = map(json.loads, p.stdout.splitlines())
    assert shapes == [i == j for i in range(4) for j in range(4)]
    assert args == [i == (t if v == 0 else 0) for t in (1, 2) for v in range(4) for i in range(3)]
    return len(shapes) + len(args) + len(cases)


def interfaces(file):
    extra = [{"name": key, "inputs": [{"name": "key", "type": {"handle": "berth"}}]}
             for key in ("handles", "bind")]
    expanded = dict(file, actions=file["actions"] + extra)
    _, cs, rs, _ = hosts.generate(expanded)
    with TemporaryDirectory() as tmp:
        d = Path(tmp)
        (d / "sample.rulebook.json").write_text(json.dumps(expanded))
        original = [csharp(d), rust(d)]
    for key, (_, c, r) in predictions.items():
        if key in ("issue", "locate"):
            c, r = key.capitalize(), key
        for methods in (original[0], cs):
            assert any(f"string? {c}(string " in m for m in methods), methods
        for methods in (original[1], rs):
            assert any(f"fn {r}(&mut self, " in m and "String) -> Option<String>" in m for m in methods), methods


def helpers(directory, independent):
    cs = """using System;
using Reglur.Driver;
static void Reject(Action call, string parameter) {
    try { call(); } catch (ArgumentNullException e) when (e.ParamName == parameter) { return; }
    throw new Exception(parameter);
}
var r = new Run(id: "r", scenario: "Visit");
if (r.Id != "r" || r.Scenario != "Visit" || r.Equals(new Run("r","Visit"))) throw new Exception();
Reject(() => new Run(null!, ""), "id");
Reject(() => new Run("", null!), "scenario");
Reject(() => r.Name(null!), "plain");
Reject(() => r.Plain(null!), "name");
"""
    rs = """use reglur_driver::Run;
fn main() {
    let r = Run::new(String::from("r"), "Visit");
    assert_eq!((r.id(), r.scenario()), ("r","Visit"));
    assert_eq!(r, r.clone());
    assert_ne!(r, Run::new("r", "Other"));
    assert_ne!(r, Run::new("s", "Visit"));
"""
    for i, (run_id, text) in enumerate(cases):
        suffix = "-" + run_id
        plain = text.removesuffix(suffix)
        cs += f'''var run{i} = new Run("{run_id}", "");
if (run{i}.Name(plain: "{text}") != "{text+suffix}" || run{i}.Plain(name: "{text}") != "{plain}") throw new Exception();
'''
        rs += f'''assert_eq!(Run::new("{run_id}", "").name("{text}"), "{text+suffix}");
let plain = Run::new("{run_id}", "").plain("{text}");
assert_eq!(plain, "{plain}");
'''
    (directory / "Program.cs").write_text(cs, encoding="utf8")
    (directory / "src").mkdir(exist_ok=True)
    (directory / "src/main.rs").write_text(rs + "}\n", encoding="utf8")
    if independent:
        (directory / "Marina.cs").unlink()
        subprocess.run(["rustc", "--edition=2021", "src/main.rs", "--extern",
                        "reglur_driver=libreglur_driver.rlib", "-o", "helpers.exe"], cwd=directory, check=True)
        subprocess.run([directory / "helpers.exe"], cwd=directory, check=True)
    else:
        subprocess.run(["cargo", "run", "--quiet", "--offline"], cwd=directory, check=True)
    subprocess.run(["dotnet", "run", "--no-restore", "-p:DefineConstants=DRIVER"], cwd=directory, check=True)


def exchange(directory, command):
    start = {"start": {"scenario": "Visitor", "run": "r", "within": 5000}}

    def step(action, value):
        key = "berth" if action == "locate" else "owner"
        return {"perform": {"action": {action: {key: value}}, "thorough": True}}

    def report(value, notices=()):
        return {"performed": {"returned": value, "announced": list(notices), "sightings": []}}

    for owner in ["", "Jo-r-r", " 港 ", "?berth-7", "Jo-é"]:
        berth = "?berth-7"
        messages = [start, step("locate", berth), step("issue", owner), step("locate", berth),
                    step("lookup", owner), step("issue", owner), step("lookup", owner),
                    start, step("lookup", owner), "stop"]
        expected = ["started", report(None), report(berth, [owner]), report(berth), report(berth),
                    report("B2-r", [owner]), report("B2-r"), "started", report(None)]
        result = run(directory, command, messages)
        assert result == (0, False, expected), result
    for action in ("issue", "locate"):
        for bad in [None, 1, {"$handle": {"kind": "berth", "index": 1}}, {"$own": {"kind": "sailor", "text": "Jo"}}]:
            code, _, replies = run(directory, command, [start, step(action, bad), "stop"])
            assert code == 1 and replies == ["started"], (code, replies)


def replay(directory, command, path):
    driver = [str(directory / c) if (directory / c).exists() else str(c) for c in command]
    p = subprocess.run([lean, "--run", directory / "MarinaMain.lean", "run", *driver], cwd=here,
                       env=dict(os.environ, LEAN_PATH=str(path)), capture_output=True, encoding="utf8", timeout=60)
    assert p.returncode == 0 and "2 passed" in p.stdout + p.stderr, p.stdout + p.stderr


if __name__ == "__main__":
    source = published()
    file = schemas(source)
    interfaces(file)
    for path in paths:
        count = decisions(path)
    for build in (reference, hosts.build):
        with TemporaryDirectory() as tmp:
            directory = Path(tmp)
            (directory / "MarinaMain.lean").write_text(source +
                "\ndef main (args : List String) : IO UInt32 := Marina.rulebook.main args\n", encoding="utf8")
            commands = build(directory, file, "Marina" if build is reference else here / "Marina")
            for command in commands:
                exchange(directory, command)
                for path in paths:
                    replay(directory, command, path)
            helpers(directory, build is hosts.build)
    print(f"Marina: {count} decisions per compiler, 52 host conversations and 8 crossed replays matched")
