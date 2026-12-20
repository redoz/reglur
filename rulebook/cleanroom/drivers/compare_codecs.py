"""Pass the same JSON token sequences to standalone codecs and generated drivers."""
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import codecgen
from compare_types import contract, drivers, here, root


def compact(value):
    return json.dumps(value, ensure_ascii=False, separators=(",", ":"), sort_keys=True)


def cases(name, samples, target):
    for i, sample in enumerate(samples):
        yield f"sample {i}", compact(sample), sample
    sample = samples[-1]
    yield "escaped Unicode", json.dumps(sample), sample
    if name == "Atlas":
        base = samples[0]
        yield "reordered", json.dumps(dict(reversed(base.items()))), base
        yield "extra field", compact({**base, "extra": [1, False]}), base
        yield "missing optional", compact({k: v for k, v in base.items() if k != "legend"}), None
        yield "wrong bool", compact({**base, "visible": 1}), None
        yield "wrong list", compact({**base, "rows": [None]}), None
        yield "wrong case", compact({**base, "legend": "Missing"}), None
        yield "fieldless payload", compact({**base, "legend": {"missing": None}}), None
        yield "duplicate field", compact(base).replace('"sheet_no":0', '"sheet_no":1,"sheet_no":0'), None
        yield "escaped duplicate", compact(base).replace('"visible":', '"visibl\\u0065":true,"visible":'), None
        yield "unknown field twice", compact(base)[:-1] + ',"z":1,"z":2}', None
        yield "duplicate in extra object", compact(base)[:-1] + ',"z":{"a":1,"a":2}}', None
        yield "fraction in extra field", compact(base)[:-1] + ',"z":3.5}', None
        yield "overflow in extra field", compact(base)[:-1] + ',"z":9223372036854775808}', None
        yield "lone surrogate in extra field", compact(base)[:-1] + r',"z":"\ud800"}', None
        yield "invalid key", compact(base)[:-1] + r',"\ud800":1}', None
        yield "signed 64-bit minimum", compact(base)[:-1] + ',"z":-9223372036854775808}', base
        yield "signed 64-bit maximum", compact(base)[:-1] + ',"z":9223372036854775807}', base
        yield "escaped key", compact(base).replace("sheet_no", r"sheet\u005fno"), base
        for token in ("-1", "-0", "0.0", "1e2", "true", '"0"', "null", "2147483648", "4294967295", "4294967296"):
            maximum = 2147483647 if target == "csharp" else 4294967295
            expected = base if token == "-0" else None
            if token.isdigit() and int(token) <= maximum:
                expected = {**base, "sheet_no": int(token)}
            yield "natural " + token, compact(base).replace('"sheet_no":0', '"sheet_no":' + token), expected
        for n in (-2147483649, 2147483648):
            yield f"signed {n}", compact(sample).replace("-2147483648", str(n)), None
        yield "null list member", compact(sample).replace('"Höfn"', 'null'), None
        yield "surrogate", compact(sample).replace('"Höfn"', r'"\ud800"'), None
        yield "unknown enum", compact(sample).replace('"metre"', '"Metre"'), None
    else:
        body = samples[1]["delivery"]
        yield "extra payload", compact({"delivery": {**body, "extra": 0}}), samples[1]
        yield "missing payload", '"delivery"', None
        yield "two cases", compact({"delivery": body, "rerouted": {}}), None
        yield "duplicate tag", '{"cancelled":{},"cancelled":{}}', None
        yield "empty tag", '{}', None
        yield "extra nested key", compact(sample).replace('"code":"01"', '"code":"01","k":0'), sample
        yield "renamed nested key", compact(sample).replace('"code"', '"Code"'), None
        yield "null text", compact(sample).replace('"01"', 'null'), None
        yield "empty string", compact(sample).replace('"01"', '""'), json.loads(compact(sample).replace('"01"', '""'))
        yield "escaped slash", compact(sample).replace('"01"', r'"0\/1"'), json.loads(compact(sample).replace("01", "0/1"))
        yield "absent list", compact(samples[2]).replace(',"nextStops":[]', ''), None
        yield "null record", "null", None


def reference(directory, command, file, token):
    hello = {"hello": {"fingerprint": file["fingerprint"], "protocol": 2}}
    start = {"start": {"scenario": "Round trip", "run": "wire-1", "within": 5000}}
    [action] = file["actions"]
    perform = {"perform": {"action": {action["name"]: {"item": None}}, "thorough": True, "within": 5000}}
    request = compact(perform).replace('"item":null', '"item":' + token)
    data = "\n".join([compact(hello), compact(start), request, '"stop"', ""])
    result = subprocess.run(command, cwd=directory, input=data, encoding="utf-8", capture_output=True, timeout=15)
    replies = list(map(json.loads, result.stdout.splitlines()))
    if replies[:2] != [hello, "started"]:
        raise ValueError(f"{command}: cannot start: {result.stderr} {replies}")
    if result.returncode == 1 and len(replies) == 2 and result.stderr.strip():
        return None
    [response] = replies[2:]
    item = response["performed"]["returned"]
    if item is None or result.returncode or response["performed"]["announced"] != [item]:
        raise ValueError(f"{command}: inconsistent report {response} {result.stderr}")
    return item


def compare(name, source):
    file, samples = contract(name, source)
    failed = []
    with TemporaryDirectory() as a, TemporaryDirectory() as b:
        standalone = codecgen.build(Path(a), file)
        generated = drivers(Path(b), name, file, echo=True)
        for lang, candidate, driver in zip(("csharp", "rust"), standalone, generated, strict=True):
            tests = list(cases(name, samples, lang))
            inputs = "".join(token + "\n" for _, token, _ in tests)
            p = subprocess.run(candidate, cwd=a, input=inputs, capture_output=True, encoding="utf-8",
                               check=True, timeout=20)
            for (label, token, expected), line in zip(tests, p.stdout.splitlines(), strict=True):
                actual = None if line == "invalid" else json.loads(line)
                other = reference(Path(b), driver, file, token)
                if compact(expected) != compact(actual) or compact(other) != compact(actual):
                    failed.append((name, lang, label, expected, actual, other))
            print(name, lang, len(tests), "comparisons")
        if name == "Atlas":
            # The request envelope adds four objects above the sheet.
            for depth in (128, 129):
                count = depth - 5
                token = compact(samples[0])[:-1] + ',"extra":' + '[' * count + '0' + ']' * count + '}'
                for command in generated:
                    if reference(Path(b), command, file, token) != (samples[0] if depth == 128 else None):
                        raise ValueError(f"{command}: wrong nesting limit at {depth}")
            program = Path(b) / "Program.cs"
            program.write_text(program.read_text().replace("var result = item;", "var result = item with { SheetNo = -1 };"))
            subprocess.run(["dotnet", "build", "--no-restore", "-v:q"], cwd=b, check=True, timeout=90)
            if reference(Path(b), generated[0], file, compact(samples[0])) is not None:
                raise ValueError("C# wrote a negative natural")
            print("Both request depth limits matched; C# rejected negative output")
    return failed


if __name__ == "__main__":
    failures = []
    html = (root / "rulebook/reglur.html").read_text(encoding="utf-8")
    catalog = json.loads(html.split('id="book">')[1].split("</script>")[0])["catalog"]
    for book, rule in (("Atlas", "numberReading"), ("Dispatch", "recordKeys")):
        [entry] = [e for e in catalog if e["id"] == "ReglurSpec.Protocol.Vocabulary." + rule]
        source = entry["description"].split("```lean\n")[1].split("\n```")[0]
        if source != (here / f"{book}.lean").read_text(encoding="utf8").strip():
            raise ValueError(f"Republish {book} before comparing")
        failures.extend(compare(book, source))
    for failure in failures:
        print(failure)
    if failures:
        raise SystemExit(f"{len(failures)} differences")
