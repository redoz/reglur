"""Competing Rust name errors in otherwise well-formed vocabulary files."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from compare_integration import cargo, here, independent_runtime, lean, root, run
from naming_reading import predictions


def fields(*names):
    return [dict(name=n, type="nat") for n in names]


def record(*names):
    return dict(record=fields(*names))


def choice(*names):
    return dict(choice=[dict(name=n, fields=[]) for n in names])


def file(types=None, actions=("measure",), inputs=(), observers=(), notices=None):
    return dict(reglur=1, rulebook="Rainfall", fingerprint="rain", types=types or {},
                returned="nat", announced=notices,
                actions=[dict(name=n, inputs=fields(*inputs)) for n in actions],
                observers=[dict(name=n, shownAs=n, slow=False, view="nat") for n in observers])


def examples():
    bad = {"bad-type": record()}
    field = {"Rain": record("bad-field")}
    collide = ("loadBatch", "load_batch")
    mixed = choice("first", "bad-case")
    mixed["choice"][0]["fields"] = fields("bad-field")
    nested = choice(*collide)
    nested["choice"][0]["fields"] = fields("bad-field")
    later = file(actions=["fill", "empty"], inputs=collide)
    later["actions"][1]["inputs"] = fields("bad-input")
    cases = choice("wet", "dry")
    cases["choice"][0]["fields"] = fields(*collide)
    cases["choice"][1]["fields"] = fields("bad-later")
    return {
        "type_method": file(bad, ["bad-method"]),
        "method_field": file(field, ["bad-method"]),
        "field_input": file(field, inputs=["bad-input"]),
        "type_reserve": file({"Driver": record(), **bad}),
        "method_reserve": file(actions=["limit","bad-method"]),
        "empty_type": file(bad, []),
        "empty_field": file(field, []),
        "field_order": file({"Zone": record("bad-z"), "Area": record("bad-a")}),
        "case_field": file({"Rain": mixed}),
        "case_collision": file({"Rain": choice(*collide, "bad-case")}),
        "field_collision": file({"Rain": record(*collide, "bad-field")}),
        "method_collision": file(actions=[*collide, "bad-method"]),
        "input_collision": file(inputs=[*collide, "bad-input"]),
        "input_observer": file(inputs=["bad-input"], observers=["bad-observer"]),
        "input_method": file(actions=["fill","bad-method"], inputs=["bad-input"]),
        "reserve_collision": file(actions=["limit",*collide]),
        "observer_collision": file(actions=collide, observers=["bad-observer"]),
        "two_reserves": file(actions=["limit","announced"], notices="nat"),
        "silent": file(actions=["announced","limit"]),
        "reserved_observer": file(actions=[], observers=["limit"]),
        "invalid_observer": file(actions=[], observers=["bad-observer"]),
        "empty": file(actions=[]),
        "driver": file({"Driver": record("bad-field")}),
        "type_duplicates": file({"Driver": record(), "self": record(), "self_": record()}),
        "type_invalid": file({"self": record(), "self_": record(), **bad}),
        "reverse_order": file({"Area": record("bad-a"), "Zone": record("bad-z")}),
        "case_before_fields": file({"Rain": nested}),
        "case_payloads": file({"Rain": cases}),
        "input_order": later,
        "observer_after_action": file(actions=["bad-action"], observers=["bad-observer"]),
        "cross_methods": file(actions=["loadBatch"], inputs=["bad-input"], observers=["load_batch"]),
        "cross_types": file({"First": record(*collide), "Second": choice("bad-case")}),
        "first_repeat": file(actions=["loadBatch","rainFall","rain_fall","load_batch"]),
        "same_original": file(actions=["fill","fill","bad-action"]),
        "escaped_fields": file({"Rain": record("self","self_")}),
        "escaped_method": file(actions=["Match","match"]),
        "two_invalid": file({"Rain": record("bad-first","bad-second")}),
        "reserved_input": file(actions=["limit"], inputs=["bad-input"]),
        "converted": file({"Rain": choice("_1", "bad-later")}),
        "empty_stem": file({"Rain": choice("__", "bad-later")}),
        "duplicate_field": file({"Rain": record("gate","gate")}),
        "duplicate_case": file({"Rain": choice("first","First")}),
    }


def request(book):
    def members(entries, key):
        return "[" + ",".join(f'("{e["name"]}",{names(e[key])})' for e in entries) + "]"

    def names(entries):
        return json.dumps([e["name"] for e in entries])

    types = []
    for name, definition in book["types"].items():
        if "record" in definition:
            body = ".record " + names(definition["record"])
        else:
            body = ".choice " + members(definition["choice"], "fields")
        types.append(f'("{name}",{body})')
    return (f'⟨[{",".join(types)}],{members(book["actions"], "inputs")},'
            f'{names(book["observers"])},{json.dumps(book["announced"] is not None)}⟩')


def decisions(books, independent):
    bases = [root / "rulebook/independent"] if independent else [root, root / "rulebook"]
    search = os.pathsep.join(str(base / ".lake/build/lib/lean") for base in bases)
    source = """import ReglurSpec.Vocabulary
open Lean ReglurSpec.Protocol.Vocabulary
def priority := rules_for% [rustNaming]
def scope := rules_for% [rustScope]
def describe (book : NativeNames) : List String :=
  let issue := firstRustNameIssue book
  if !priority.permits book issue || priority.permits book none then []
  else match issue with
    | some (.invalid name) => [name]
    | some (.collision a b c) => [a,b,c]
    | some .driverType => ["Driver"]
    | some .noActions => ["no actions"]
    | none => []
#guard scope.permits (.field, ["loadBatch","load_batch","bad-name"]) (some (.invalid "bad-name"))
#guard scope.permits (.method, ["loadBatch","load_batch"]) (some (.collision "loadBatch" "load_batch" "load_batch"))
#guard scope.permits (.variant, ["wet","dry"]) none
set_option maxHeartbeats 2000000
"""
    inputs = ",".join(map(request, books.values()))
    source += f'#eval IO.println (toJson (([{inputs}] : List NativeNames).map describe)).compress\n'
    p = subprocess.run([lean, "--stdin"], input=source, cwd=here, env=dict(os.environ, LEAN_PATH=search),
                       capture_output=True, encoding="utf8", timeout=90)
    assert not p.returncode, (p.stdout + p.stderr)[:900]
    return dict(zip(books, json.loads(p.stdout.splitlines()[-1]), strict=True))


def compile_all(independent):
    with TemporaryDirectory() as tmp:
        d = Path(tmp)
        cargo(d, independent_runtime(d) if independent else root / "rust/reglur-driver")
        books = examples()
        for key, book in books.items():
            (d / key).write_text(json.dumps(book))
        lines = [f'mod {key} {{ reglur_driver::rulebook!("{key}"); }}' for key in books]
        (d / "src/lib.rs").write_text("\n".join(lines))
        code, log = run(d, "cargo", "check", "--offline", "--message-format=json")
        errors = {}
        for line in log.splitlines():
            if not line.startswith("{"):
                continue
            msg = json.loads(line).get("message", {})
            if msg.get("level") != "error":
                continue
            span = next(s for s in msg["spans"] if s["is_primary"])
            index = span["line_start"] - 1
            key = list(books)[index]
            assert span["column_start"] == lines[index].index("reglur_driver") + 1
            assert key not in errors and str(d / key) in msg["message"], msg["message"]
            errors[key] = msg["message"].split(str(d / key))[-1]
        assert code and errors.keys() == books.keys(), log[-700:]
        expected = decisions(books, independent)
        for key, names in expected.items():
            message = errors[key]
            quoted = message.replace("'", '"')
            assert names and all(n in message for n in names), (key, names, message)
            if len(names) == 3:
                a, b, native = names
                assert f"`{native}`" in message, message
                assert f'"{a}"' in quoted and f'"{b}"' in quoted.split(f'"{a}"', 1)[1], message
            elif names[0] not in ("Driver", "no actions"):
                assert f'"{names[0]}"' in quoted, message
        return expected


if __name__ == "__main__":
    with ThreadPoolExecutor(2) as pool:
        a, b = pool.map(compile_all, [False, True])
    assert a == b
    changes = sum(a[key][-1] != guess for key, guess in predictions.items())
    print(f"Rainfall: {changes} corrections to {len(predictions)} first predictions; "
          f"both generators matched {len(a)} first diagnostics and both compilers matched 3 scope checks")
