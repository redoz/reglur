"""Use the same declaration source on two isolated import paths."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from reading import bakery, expected_script, first_reading, may_omit, members, title_valid

here = Path(__file__).resolve().parent
root = here.parents[2]
paths = [root / ".lake/build/lib/lean", root / "rulebook/independent/.lake/build/lib/lean"]
lean = shutil.which("lean") or Path.home() / ".elan/bin/lean"


def compile_source(text, path):
    p = subprocess.run([lean, "--stdin"], cwd=here, input=text, capture_output=True,
                       env=dict(os.environ, LEAN_PATH=str(path), LEAN_NUM_THREADS="2"),
                       encoding="utf8", timeout=40)
    if p.returncode:
        return False, p.stdout + p.stderr
    if "PANIC" in p.stdout + p.stderr:
        raise ValueError(p.stdout + p.stderr)
    return True, p.stdout


def variants(s):
    yield "grouped", s
    default = s.replace("(whole sliced : Nat)", "(whole : Nat) (sliced : Nat := 2)")
    yield "explicit default", default
    yield "omit function default", default.replace(" (sliced := 2)", "")
    yield "omit field default", s.replace(" (size := 2)", "")
    yield "implicit", s.replace("(whole sliced : Nat)", "{whole : Nat} (sliced : Nat)")
    yield "instance", s.replace("(whole sliced : Nat)", "[whole : Inhabited Nat] (sliced : Nat)").replace(
        "m.stock + whole", "m.stock + whole.default")
    yield "anonymous", s.replace("(whole sliced : Nat)", "(_ : Nat) (sliced : Nat)").replace(
        "m.stock + whole", "m.stock").replace("{whole}", "1")
    yield "missing display", s.replace('  name := "stock count"\n', "")
    yield "empty display", s.replace('"stock count"', '""')
    yield "duplicate display", s.replace('"stock count"', '"on display"')
    yield "duplicate observer", s.replace("def count :", "def Audit.shelf :")
    yield "orphan handler", s.replace("declare_actions", """@[handler]
def stray (m : Model) (_n : Nat) : Reglur.Outcome Model Nat String := ⟨0, [], m⟩
declare_actions""")
    yield "extra handler input", s.replace("(order : Sell)", "(order : Sell) (_x : Nat)")
    yield "dependent", s.replace("(whole sliced : Nat)", "(whole : Nat) (sliced : Fin whole)").replace(
        "whole + sliced", "whole + sliced.val")
    yield "earlier default", default.replace("sliced : Nat := 2", "sliced : Nat := whole + 1").replace(" (sliced := 2)", "")
    yield "tactic default", default.replace("sliced : Nat := 2", "sliced : Nat := by exact 2").replace(" (sliced := 2)", "")
    yield "anonymous request", s.replace("(order : Sell)", "(_ : Sell)").replace("order.boxes * order.size", "6")
    yield "anonymous model", s.replace("stockShelf (m : Model)", "stockShelf (_ : Model)").replace(
        "{ m with stock := loaves }", "⟨loaves⟩")
    yield "request default", s.replace("(order : Sell)", "(order : Sell := ⟨1, 2⟩)")
    yield "implicit fixture", s.replace("(loaves : Nat)", "{loaves : Nat}")
    yield "model default", default.replace("sliced : Nat := 2", "sliced : Nat := m.stock")
    yield "fixture default", s.replace("(loaves : Nat)", "(loaves : Nat := 12)").replace("stockShelf 12", "stockShelf")
    yield "strict implicit", s.replace("(whole sliced : Nat)", "⦃whole : Nat⦄ (sliced : Nat)")
    yield "implicit field", s.replace("  boxes : Nat", "  {boxes : Nat}")
    yield "implicit model", s.replace("stockShelf (m : Model)", "stockShelf {m : Model}")
    yield "duplicate input", s.replace("(whole sliced : Nat)", "(whole : Nat) (whole : Nat)").replace(
        "whole + sliced", "whole + whole").replace("{sliced}", "{whole}")
    yield "missing handler", s.replace("@[handler]", "")
    yield "implicit request", s.replace("(order : Sell)", "{order : Sell}")
    yield "duplicate handler", s.replace("declare_actions", """@[handler]
def another (m : Model) (r : Sell) := serve m r
declare_actions""")
    yield "handler as action", s.replace("@[handler]", "@[handler, action]")
    yield "request fixture", s.replace('@[action "sell', '@[fixture "sell')
    yield "blank display", s.replace('"stock count"', '"  "')
    yield "different case", s.replace('"stock count"', '"On display"')
    yield "same as code", s.replace('"stock count"', '"shelf"')
    yield "computed display", s.replace('"stock count"', '"stock" ++ " count"')
    yield "literal constant", s.replace("@[observer]\ndef count", 'def caption := "stock count"\n@[observer]\ndef count').replace(
        'name := "stock count"', 'name := caption')
    yield "opaque slow", s.replace("@[observer]\ndef count", "opaque delay : Bool := true\n@[observer]\ndef count").replace(
        "slow := true", "slow := delay")
    yield "view parameter", s.replace("def count :", "def count (_x : Nat) :")
    yield "observer alias", s.replace("@[observer]\ndef count : Reglur.Observer Model Reading", """abbrev Counter := Reglur.Observer Model Reading
@[observer]
def count : Counter""")
    yield "view alias", s.replace("@[observer]\ndef count : Reglur.Observer Model Reading",
                                  "abbrev Snapshot := Reading\n@[observer]\ndef count : Reglur.Observer Model Snapshot")
    yield "scalar view", s.replace("def count : Reglur.Observer Model Reading", "def count : Reglur.Observer Model Nat").replace(
        "slow := true\n  sees m := ⟨m.stock⟩", "slow := true\n  sees m := m.stock")
    yield "empty fixture title", s.replace(bakery[0][3], "")
    yield "fixture model placeholder", s.replace(bakery[0][3], "{m}")
    yield "request placeholder", s.replace(bakery[1][3], "{order}")
    yield "no title", s.replace(' "' + bakery[2][3] + '"', "")
    yield "braces in value", s.replace("(whole sliced : Nat)", "(whole : String) (sliced : Nat)").replace(
        "m.stock + whole", "m.stock + whole.length").replace("whole := 1", 'whole := "{sliced}"')
    for title in titles:
        yield "title " + title, s.replace(bakery[2][3], title)


titles = ["", "  ", "return", "{whole}", "{sliced}{whole}{whole}", "{ whole }", "{m}", "{}",
          "}", "{", "a{{whole}}", "{whole}}", "{whole}{bad}", "{WHOLE}"]

adapter = """
open Bakery Lean
#eval IO.println (Json.mkObj [
  ("file",(Json.parse rulebook.vocabulary.get!).toOption.get!),
  ("actions",toJson (rulebook.scripts.map fun script => script.steps.map fun step => step.actions)),
  ("examples",toJson rulebook.examples.toOption),
  ("catalog",(Json.parse rulebook.catalog).toOption.get!)]).compress
"""


def accepted(name):
    if name.startswith("title "):
        return title_valid(name[6:], bakery[2][2])
    if name == "omit function default":
        return may_omit(False, True)
    if name == "omit field default":
        return may_omit(True, True)
    return first_reading.get(name, name in {"earlier default", "fixture default", "tactic default", "different case",
        "anonymous model", "anonymous request", "view alias",
        "same as code", "literal constant", "observer alias", "empty fixture title", "no title", "braces in value"})


def check_case(case):
    name, text = case
    expected = accepted(name)
    data = []
    for path in paths:
        ok, out = compile_source(text + (adapter if expected else ""), path)
        if ok != expected:
            raise ValueError(f"{name!r} expected {expected} on {path}: {out[:450]}")
        if ok:
            data.append(json.loads(out.splitlines()[-1]))
        elif "error" not in out or "panic" in out.lower():
            raise ValueError(f"{name}: {out}")
        elif name in {"implicit", "instance", "anonymous", "dependent", "duplicate input", "implicit fixture",
                      "strict implicit", "implicit field", "implicit model", "model default", "missing handler",
                      "extra handler input"}:
            line = text.splitlines().index("declare_actions") + 1
            if f"<stdin>:{line}:" not in out:
                raise ValueError(f"expected rejection at declare_actions: {out[:300]}")
        elif name in {"duplicate display", "duplicate observer", "blank display", "empty display", "scalar view",
                      "computed display", "opaque slow", "view parameter"}:
            line = text.splitlines().index('declare_rulebook "Bakery"') + 1
            if f"<stdin>:{line}:" not in out:
                raise ValueError(f"expected rejection at declare_rulebook: {out[:300]}")
        elif name.startswith("title ") or "placeholder" in name:
            attr = {"fixture model placeholder": '@[fixture "{m}"]',
                    "request placeholder": '@[action "{order}"]'}.get(name, '@[action "' + name[6:] + '"]')
            line = text.splitlines().index(attr) + 1
            if f"<stdin>:{line}:" not in out:
                raise ValueError(f"expected title rejection at attribute: {out[:300]}")
    if not expected:
        return False
    if data[0] != data[1]:
        for key in data[0]:
            if data[0][key] != data[1][key]:
                raise ValueError(f"{name}: {key} {data[0][key]} vs {data[1][key]}")
    d = data[0]
    rows = d["examples"][0]["steps"]
    if name in {"grouped", "explicit default", "earlier default", "omit function default", "fixture default",
                "tactic default", "anonymous model", "anonymous request", "view alias"}:
        actions, observers = members(bakery)
        calls, captions = expected_script()
        if (d["file"]["actions"] != actions or d["file"]["observers"] != observers or d["actions"] != calls
                or [row["text"] for row in rows] != captions or [row["response"] for row in rows] != [12, 6, 9]):
            raise ValueError((name, d))
    if name == "braces in value" and rows[-1]["text"] != "return {sliced} whole and 2 sliced":
        raise ValueError(rows)
    if name.startswith("title "):
        template = name[6:]
        if rows[-1]["text"] != template.format(whole=1, sliced=2) or d["catalog"][1]["template"] != template:
            raise ValueError((name, d))
    if name == "no title" and d["catalog"][1]["template"] is not None:
        raise ValueError("absent title became an explicit template")
    return True


def published():
    html = (root / "rulebook/reglur.html").read_text(encoding="utf8")
    entries = json.loads(html.split('id="book">')[1].split("</script>")[0])["catalog"]
    [entry] = [e for e in entries if e["id"] == "ReglurSpec.Authoring.mayOmit"]
    [source] = re.findall(r"```lean\n(.*?)\n```", entry["description"], re.S)
    if source != (here / "Bakery.lean").read_text(encoding="utf8").strip():
        raise ValueError("republish Bakery")
    return source


def check_rules():
    cases = [[("shelf", "display"), (code, display)] for code in ("count", "shelf")
             for display in ("display", "Display", " display", "shelf", "", "  ")]
    expected = []
    for pair in cases:
        try:
            members([("observer", code, False, name) for code, name in pair])
            expected.append(True)
        except ValueError:
            expected.append(False)
    def literal(value):
        return json.dumps(value, ensure_ascii=False)
    names = "[" + ",".join("[" + ",".join(f"({literal(a)},{literal(b)})" for a, b in pair)
                           + "]" for pair in cases) + "]"
    text = f"""import ReglurSpec.Language
open Lean ReglurSpec.Authoring
def whole : InputBinder := ⟨"whole", true, true, false⟩
example : stepBinders [whole] true := by unfold stepBinders; decide
example : stepBinders [whole,whole] false := by unfold stepBinders; decide
example : stepBinders [{{whole with name := ""}}] false := by unfold stepBinders; decide
example : stepBinders [{{whole with explicit := false}}] false := by unfold stepBinders; decide
example : stepBinders [{{whole with fixedType := false}}] false := by unfold stepBinders; decide
example : stepBinders [{{whole with defaultReadsModel := true}}] false := by unfold stepBinders; decide
local instance (s : List String × String) : Decidable (validTitle s true) := by
  unfold validTitle; infer_instance
local instance (s : List (String × String)) : Decidable (observerNames s true) := by
  unfold observerNames; infer_instance
local instance (s : StepInput) : Decidable (mayOmit s true) := by
  unfold mayOmit; infer_instance
#eval IO.println (toJson [
  {literal(titles)}.map (fun s => decide (validTitle (["whole","sliced"],s) true)),
  {names}.map (fun s => decide (observerNames s true)),
  [false,true].flatMap (fun field => [false,true].map fun d => decide (mayOmit ⟨field,d⟩ true))]).compress
"""
    ok, output = compile_source(text, os.pathsep.join(map(str, [paths[0], root / "rulebook/.lake/build/lib/lean"])))
    if not ok or json.loads(output) != [[title_valid(t, bakery[2][2]) for t in titles], expected,
                                        [may_omit(f, d) for f in (False, True) for d in (False, True)]]:
        raise ValueError(output)
    print("Published rules matched 6 binder, 14 title, 12 observer naming and 4 default decisions")


if __name__ == "__main__":
    check_rules()
    with ThreadPoolExecutor(4) as pool:
        results = list(pool.map(check_case, variants(published())))
    print(f"Both compilers matched {sum(results)} complete books and {results.count(False)} rejections")
