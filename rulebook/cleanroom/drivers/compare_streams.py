"""Check Meter and fault-injecting custom streams against both Rust runtimes."""
from concurrent.futures import ThreadPoolExecutor
from itertools import product
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from compare_integration import cargo, here, independent_runtime, lean, root, run
from stream_reading import predictions


def published():
    html = (root / "rulebook/reglur.html").read_text(encoding="utf8")
    catalog = json.loads(html.split('id="book">')[1].split("</script>")[0])["catalog"]
    [entry] = [e for e in catalog if e["id"] == "ReglurSpec.Protocol.streamEffect"]
    [src] = re.findall(r"```rust\n(.*?)\n```", entry["description"], re.S)
    assert src == (here / "Meter.rs").read_text(encoding="utf8").strip()
    return src


def decisions(independent):
    bases = [root / "rulebook/independent"] if independent else [root, root / "rulebook"]
    search = os.pathsep.join(str(base / ".lake/build/lib/lean") for base in bases)
    source = """import ReglurSpec.Protocol
open ReglurSpec.Protocol
def effects := rules_for% [streamEffect]
def failures := rules_for% [streamFailure]
def inputs : List StreamInput :=
  [.blank,.stop,.eof,.readFailure,.rejected,.reply,.writeFailure,.flushFailure]
def results : List StreamResult := [.next,.done,.readError,.requestError,.answerError]
def problems : List DriverFailure :=
  [.read "cause",.reject "line" "cause",.panic "line" (some "cause"),.panic "line" none,
   .answer "line" "cause"]
#eval IO.println (Lean.toJson (inputs.map fun i =>
  results.flatMap fun r => [false,true].flatMap fun w => [false,true].map fun f =>
    effects.permits i ⟨w,f,r⟩)).compress
#eval IO.println (Lean.toJson (problems.map fun p =>
  results.flatMap fun r => [none,some "line"].flatMap fun l =>
    [false,true].flatMap fun b => [none,some "cause"].map fun m =>
      failures.permits p (r,l,b,m))).compress
"""
    proc = subprocess.run([lean, "--stdin"], input=source, cwd=here, env=dict(os.environ, LEAN_PATH=search),
                          capture_output=True, encoding="utf8", timeout=60)
    assert not proc.returncode, proc.stdout + proc.stderr
    effects, failures = map(json.loads, proc.stdout.splitlines())
    stages = ["next", "done", "read", "request", "answer"]
    flags = [False, True]
    def check(rows, options, expected):
        options = list(options)
        for row, answer in zip(rows, expected, strict=True):
            assert [v for v, ok in zip(options, row, strict=True) if ok] == [answer]

    check(effects, product(stages, flags, flags), [
        ("next", False, False), ("done", False, False), ("done", False, False),
        ("read", False, False), ("request", False, False), ("next", True, True),
        ("answer", True, False), ("answer", True, True)])
    check(failures, product(stages, [None, "line"], flags, [None, "cause"]), [
        ("read", None, False, "cause"), ("request", "line", False, "cause"),
        ("request", "line", True, "cause"), ("request", "line", True, None),
        ("answer", "line", False, "cause")])
    return sum(map(len, effects + failures))


start = '{"start":{"run":"r","scenario":"Count"}}'
action = '{"perform":{"action":null,"thorough":true}}'
started = '"started"\n'
done = {"performed": {"returned": None, "announced": [], "sightings": []}}


def examples():
    # name, input, failure injection, events, answer bytes or values, diagnostic fragments
    first = ["line", "start 1", "flush"]
    step = ["line", "call true None"]
    yield "empty", b"", "", [], "", []
    yield "unterminated", start.encode(), "", ["start 1", "flush", "drop"], started, []
    yield "stop followed by junk", b'"stop"\n\xff', "read", ["line"], "", []
    yield "whitespace", ("\u2003\n\t" + start + "\u2002\r\n\n").encode(), "", \
        ["line", *first, "line", "drop"], started, []
    yield "replacement", (start + "\n" + start + "\n").encode(), "", \
        first + ["line", "drop", "start 2", "flush", "drop"], started * 2, []
    prefix = (start + "\n").encode()
    yield "read failure", prefix, "read", first + ["drop"], started, ["read", "broken inlet"]
    yield "utf8", prefix + b'\xff\n', "", first + ["line", "drop"], started, ["read"]
    for label, request in [("malformed", "{broken"), ("unknown", '{"other":{}}'),
                           ("bad envelope", '{"perform":{"action":null}}')]:
        yield label, prefix + f"  {request} \n{start}\n".encode(), "", \
            first + ["line", "drop"], started, [request]
    message = prefix + (action + "\n" + start + "\n").encode()
    yield "flush per reply", message, "", first + step + ["flush", "line", "drop", "start 2",
                                                          "flush", "drop"], ["started", done, "started"], []
    yield "flush failure", message, "flush", first + step + ["flush", "drop"], \
        ["started", done], [action, "blocked outlet"]
    for count in (0, 1, 9, 10, 11, 71):
        events = ["line", "start 1"] if count < 10 else first + step
        yield "write failure", message, str(count), events + ["drop"], count, \
            [start if count < 10 else action, "broken outlet"]
    bad = start.replace('"r"', '"bad"')
    yield "factory panic", prefix + (bad + "\n").encode(), "", first + ["line", "drop", "start 2", "hook"], \
        started, [bad, "panic", "factory unavailable"]
    for tag, reason in [("error", "dry tank"), ("panic", "burst pipe"),
                        ("owned", "broken gauge"), ("opaque", "no message")]:
        request = action.replace("null", json.dumps(tag))
        panic = tag != "error"
        yield "callback panic" if panic else "callback error", prefix + (request + "\n" + start + "\n").encode(), \
            "", first + step + (["hook"] if panic else []) + ["drop"], started, \
            [request, reason] + (["panic"] if panic else [])


def compare(src, independent):
    with TemporaryDirectory() as tmp:
        d = Path(tmp)
        cargo(d, independent_runtime(d) if independent else root / "rust/reglur-driver")
        (d / "src/main.rs").write_text(src, encoding="utf8")
        (d / "src/bin").mkdir()
        (d / "src/bin/probe.rs").write_bytes((here / "stream_probe.rs").read_bytes())
        code, output = run(d, "cargo", "build", "--offline", "--quiet")
        assert code == 0, output
        suffix = ".exe" if os.name == "nt" else ""
        binary = d / "target/debug"
        subprocess.run([binary / ("river" + suffix)], check=True, timeout=10)
        count = 0
        for label, data, mode, events, replies, fragments in examples():
            proc = subprocess.run([binary / ("probe" + suffix), mode], input=data, capture_output=True, timeout=10)
            assert not proc.returncode and not proc.stderr, (label, proc.stderr)
            *trace, result, raw = proc.stdout.decode().splitlines()
            assert trace == events, (label, trace, events)
            actual = json.loads(raw.removeprefix("bytes "))
            if isinstance(replies, int):
                assert len(actual) == replies and actual.startswith(started[:replies])
            elif isinstance(replies, list):
                assert actual.endswith("\n") and list(map(json.loads, actual.splitlines())) == replies
            else:
                assert actual == replies, (label, actual)
            if fragments:
                assert result.startswith("result Err("), (label, result)
                error = json.loads(result[len("result Err("):-1])
                assert all(x in error for x in fragments), (label, error, fragments)
                if label in ("write failure", "flush failure"):
                    assert "answer" in error, error
                if label == "callback error":
                    assert "panic" not in error, error
            else:
                assert result == "result Ok(())", result
            if label == "flush per reply":
                assert predictions[label] == (trace.count("flush") == len(replies))
            elif label in predictions:
                assert predictions[label] == ("error" if fragments else "ok")
            count += 1
        return count, decisions(independent)


if __name__ == "__main__":
    source = published()
    with ThreadPoolExecutor(2) as pool:
        a, b = pool.map(lambda independent: compare(source, independent), [True, False])
    assert a == b
    print(f"Meter: both runtimes passed the published caller and {a[0]} stream cases; "
          f"both compilers matched {a[1]} executable decisions")
