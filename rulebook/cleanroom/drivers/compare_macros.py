"""Exercise rulebook! through Cargo with an independent module per invocation."""
from concurrent.futures import ThreadPoolExecutor
from copy import deepcopy
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from compare_integration import cargo, here, independent_runtime, lean, published, root, run
from macro_reading import arguments


def check_rules(independent, examples):
    bases = [root / "rulebook/independent"] if independent else [root, root / "rulebook"]
    search = os.pathsep.join(str(base / ".lake/build/lib/lean") for base in bases)
    stages = ("argument manifest read json version types rulebook fingerprint actions "
              "returned announced observers definitions finite generation").split()
    checks = []
    for i, stage in enumerate(stages):
        for later in stages[i:]:
            checks.append(f"example : macroDiagnostic [.{later},.{stage}] (some .{stage}) := "
                          "by unfold macroDiagnostic; decide")
    checks.append("example : macroDiagnostic [] none := by unfold macroDiagnostic; decide")
    for tokens, verdict in [("", "false"), (".raw", "true"), (".other", "false"),
                            (".raw,.other", "false"), (".quoted []", "true"),
                            (r""".quoted ['\\','"']""", "true")]:
        checks.append(f"example : macroArgument [{tokens}] {verdict} := by unfold macroArgument; decide")
    for char in "xuntr0":
        checks.append(f"example : macroArgument [.quoted ['{char}']] false := by unfold macroArgument; decide")
    checks.append("def accepted := rules_for% [rustVocabulary]")
    for data, native, stage in examples:
        literal = json.dumps(json.dumps(data))
        issue = f"(some .{stage})" if stage else "none"
        checks.append(f"#guard accepted.permits ((Lean.Json.parse {literal}).toOption.get!, "
                      f"{json.dumps(native)}) {issue}")
    src = "import ReglurSpec.Vocabulary\nopen ReglurSpec.Protocol.Vocabulary\n" + "\n".join(checks)
    p = subprocess.run([lean, "--stdin"], input=src, cwd=here, env=dict(os.environ, LEAN_PATH=search),
                       capture_output=True, encoding="utf8", timeout=90)
    assert not p.returncode, (p.stdout + p.stderr)[:900]
    return len(checks) - 1


def no_manifest(d, lib):
    env = dict(os.environ)
    env.pop("CARGO_MANIFEST_DIR", None)
    for arg, detail in [('"missing"', "CARGO_MANIFEST_DIR"), ('"missing",', "Cargo.toml")]:
        p = subprocess.run(["rustc", "--edition=2021", "--crate-type=lib", "--emit=metadata",
                            "--extern", f"reglur_driver={lib}", "-"],
                           input=f"reglur_driver::rulebook!({arg});", cwd=d, env=env,
                           encoding="utf8", capture_output=True, timeout=30)
        assert p.returncode and detail in p.stderr and "panicked" not in p.stderr, p.stderr


def invalid_files(file):
    yield "version", {"reglur": True}, "version"
    yield "future", dict(file, reglur=2), "version"
    yield "types", {"reglur": 1, "actions": []}, "types"
    yield "book", dict(file, rulebook=False, fingerprint=None), "rulebook should|rulebook:"
    yield "print", dict(file, fingerprint=None, actions=None), "fingerprint"
    yield "actions", dict(file, actions=[{}], returned=None), "actions[0]"
    yield "absent", dict(file, types={}, returned=None), "actions[0].inputs[0].type"
    yield "result", dict(file, returned={"ref": "Rain"}, announced="other"), "returned"
    yield "notice", dict(file, announced="bad", observers=None), "announced"
    yield "slow", dict(file, observers=[dict(name="peek", shownAs="p", slow=1)]), "observers[0].slow"
    yield "field", dict(file, types=dict(file["types"], Rain={"record": [None]})), "types.Rain.record[0]"
    yield "emptyActions", dict(file, actions=[]), "no actions"
    yield "cycle", dict(file, actions=[], types=dict(file["types"], Rain={
        "record": [{"name": "more", "type": {"ref": "Rain"}}]})), "finite"
    yield "options", dict(file, returned={"option": {"option": "string"}}), "adjacent"


def build(file, independent):
    with TemporaryDirectory() as tmp:
        d = Path(tmp)
        cargo(d, independent_runtime(d) if independent else root / "rust/reglur-driver")
        (d / "folder").mkdir()
        (d / "binary").write_bytes(b"\xff")
        clash = deepcopy(file)
        action = clash["actions"][0]
        clash["actions"].append(dict(action, name="set_gate"))
        for path, content in {"rain": json.dumps(file), "broken": "{", "empty": "",
                              "shape": "{}", "wrong": "[]", "clash": json.dumps(clash)}.items():
            (d / path).write_text(content, encoding="utf8")
        cases = dict(arguments)
        cases.update({r'"r\x61in"': "syntax", r'"r\u{61}in"': "syntax",
                      r'"a\nb"': "syntax", 'r#"rain"#suffix': "syntax",
                      r'"a\"b"': "read", r'"a\\b"': "read", '"./rain"': "ok",
                      'r"' + (d / "rain").as_posix() + '"': "ok",
                      '"shape"': "reglur", '"wrong"': "reglur", '"clash"': "set_gate"})
        extra = dict(file, fingerprint="supplied", actions=[dict(action, fixture=False)],
                     observers=[dict(name="peek", shownAs="p", slow=False, view="nat")])
        (d / "extra").write_text(json.dumps(extra))
        cases['"extra"'] = "ok"
        examples = [(file, True, None), (extra, True, None), (clash, False, "generation"),
                    ({}, True, "version"), ([], True, "version")]
        stages = {"future": "version", "book": "rulebook", "print": "fingerprint", "absent": "actions",
                  "result": "returned", "notice": "announced", "slow": "observers", "field": "definitions",
                  "emptyActions": "generation", "cycle": "finite", "options": "returned"}
        for name, value, reason in invalid_files(file):
            examples.append((value, True, stages.get(name, name)))
            (d / name).write_text(json.dumps(value), encoding="utf8")
            cases[f'"{name}"'] = reason
        for i, invalid in enumerate(['{"a":1,"\\u0061":2}', '1e0', '9223372036854775808',
                                     '"\\uD800"', '[]' * 2, '[' * 129 + ']' * 129]):
            (d / f"json{i}").write_text(invalid)
            cases[f'"json{i}"'] = "json"
        def module(i, arg):
            return f"mod m{i} {{ reglur_driver::rulebook!({arg}); }}\n"
        source = "".join(module(i, arg) for i, arg in enumerate(cases))
        (d / "src/lib.rs").write_text(source, encoding="utf8")
        code, log = run(d, "cargo", "check", "--offline", "--message-format=json")
        errors = {}
        macro = None
        for line in log.splitlines():
            if not line.startswith("{"):
                continue
            event = json.loads(line)
            if event["reason"] == "compiler-artifact" and event["target"]["kind"] == ["proc-macro"]:
                [macro] = [f for f in event["filenames"] if Path(f).suffix in (".dll", ".so", ".dylib")]
            msg = event.get("message", {})
            if msg.get("level") != "error":
                continue
            span = next(s for s in msg["spans"] if s["is_primary"])
            assert span["file_name"].replace("\\", "/") == "src/lib.rs", span
            errors.setdefault(span["line_start"]-1, []).append((span["column_start"], msg["message"]))
        assert code and errors, log[:800]
        valid = []
        for i, (arg, reason) in enumerate(cases.items()):
            if reason == "ok":
                assert i not in errors, (arg, errors.get(i))
                valid.append(module(i, arg))
                continue
            [diagnostic] = errors.pop(i, [])
            col, message = diagnostic
            assert col == module(i, arg).index("reglur_driver") + 1, (arg, col)
            assert "Traceback" not in message and "panicked" not in message, message
            if reason == "syntax":
                assert "Cargo.toml" in message and "path" in message, message
                continue
            assert str(d) in message, (arg, message)
            if arg.startswith('"') and "\\" not in arg:
                assert str(d / json.loads(arg)) in message, message
            if reason == "read":
                assert "cannot read" in message, message
            else:
                assert "cannot use" in message, message
                assert any(key in message.lower() for key in reason.lower().split("|")), (arg, message)
        assert not errors, errors
        (d / "src/lib.rs").write_text("".join(valid), encoding="utf8")
        code, log = run(d, "cargo", "check", "--offline")
        assert not code, log[:700]
        assert macro
        no_manifest(d, macro)
        return len(valid), len(cases) - len(valid) + 2, check_rules(independent, examples)


if __name__ == "__main__":
    file = published()[0]
    with ThreadPoolExecutor(2) as pool:
        a, b = pool.map(lambda independent: build(file, independent), [False, True])
    assert a == b
    print(f"Rust rulebook!: both macros matched {a[0]} valid calls and {a[1]} diagnostics; "
          f"both compilers matched {a[2]} argument, precedence and vocabulary decisions")
