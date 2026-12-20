"""Compare separate Lean commands inside rules for, including their scopes."""
from concurrent.futures import ThreadPoolExecutor
from itertools import product
import json
import os
import re
from tempfile import TemporaryDirectory

from compare_blocks import build, here, reference, run
from flume_reading import examples


def published():
    html = (here.parent / "reglur.html").read_text(encoding="utf8")
    catalog = json.loads(html.split('id="book">')[1].split("</script>")[0])["catalog"]
    [rule] = [e for e in catalog if e["id"] == "ReglurSpec.Behaviour.blockScopes"]
    [source] = re.findall(r"```lean\n(.*?)\n```", rule["description"], re.S)
    assert source == (here / "CanalGate.lean").read_text(encoding="utf8").strip()
    return source


def flume():
    for label, src, guess in examples((here / "Flume.lean").read_text(encoding="utf8")):
        problem = None
        if isinstance(label, tuple):
            command, anchor = label
            if anchor == "let litres":
                problem = "expected (reglur_step|instruction)"
            elif anchor == "tank.water :=":
                problem = "hand back"
            elif command == "def" and anchor in ("action readLevel", "end rules"):
                problem = "Unknown identifier `double`"
        elif label == "late clause":
            problem = "whenever.*before"
        elif label == "second block":
            problem = "Flume.Action.*already"
        yield label, src, problem, guess


def boundaries(s):
    head, clauses = s.split("  whenever", 1)
    header = head.split("rules for")[1]
    opening = "rules for" + header
    before, actions = s.split("  /-- Admit")
    finish = "/-- Requests for the gate. -/\nend rules"
    first = "  /-- Admit"
    middle = "  theorem fillsTwoMeasures"
    for command in ["action outside\n    hand back .level 0", "whenever True, announce .rose", "end rules"]:
        yield "outside " + command, head.replace(opening, "") + command + "\nend CanalGate", "between"
    yield "empty", before + "end rules\nend CanalGate", "no actions"
    yield "unclosed", s.replace(finish, ""), "missing `end rules`"
    yield "nested", before + opening + first + actions, "still open"
    yield "action owner", s.replace(first, "  namespace Other\n" + first).replace(
        middle, "  end Other\n" + middle), "namespace"
    yield "clause owner", head + "namespace Other\n  whenever" + clauses, "namespace"
    yield "close owner", s.replace(finish, "namespace Other\nend rules\nend Other"), "namespace"
    yield "misplaced clause", s.replace(middle, "  whenever True, announce .full\n" + middle), "whenever.*before"
    yield "bad clause step", s.replace("announce .rose", "hand back .level 2"), "announce"
    yield "helper too late", s.replace("  def capacity := 8", "").replace(
        middle, "  def capacity := 8\n" + middle), "Unknown identifier `capacity`"
    yield "action too late", s.replace(first, "  #check fill\n" + first), "Unknown identifier `fill`"
    yield "cases too late", s.replace("handing back Reply", "handing back Answer").replace(
        first, "  abbrev Answer := Reply\n" + first), "Unknown constant `Answer`"
    for name in ["Action", "perform", "before", "tank", "amount", "rose", "level"]:
        yield "not in scope " + name, s.replace(middle, f"  #check {name}\n" + middle), f"Unknown identifier `{name}`"
    yield "scoped hook", s.replace("  def capacity := 8", "  namespace Limits\n  def capacity := 8\n"
        "  end Limits").replace(first, "  open Limits in\n" + first), "Unknown identifier `capacity`"
    yield "temporary input type", s.replace(first, "  section\n  open Measures\n" + first).replace(
        "  end Measures", "  abbrev Litres := Nat\n  end Measures").replace(
        "action fill (amount : Nat)", "action fill (amount : Litres)").replace(
        middle, "  end\n" + middle), "Unknown identifier `Litres`"
    yield "late input type", s.replace("action fill (amount : Nat)", "action fill (amount : Litres)").replace(
        middle, "  abbrev Litres := Nat\n" + middle), "Unknown identifier `Litres`"


def programs(s):
    yield "published", s, 8
    yield "after close", s.replace("end CanalGate",
        "example : afterFill ⟨7⟩ = 9 := rfl\n#check Action.preview\n#check perform\nend CanalGate"), 8
    yield "ordinary implicit", s.replace("  theorem", "  def keep (x : α) := x\n  theorem"), 8
    yield "qualified input", s.replace("  end Measures", "  abbrev Litres := Nat\n  end Measures").replace(
        "action fill (amount : Nat)", "action fill (amount : Measures.Litres)"), 8
    yield "section", s.replace("  /-- Admit", "  section\n  /-- Admit").replace(
        "  theorem", "  end\n  theorem"), 8
    yield "reopen", s.replace("  theorem", "end CanalGate\nnamespace CanalGate\n  theorem"), 8
    yield "scoped open", s.replace("  /-- Admit", "  open Measures in\n  /-- Admit").replace(
        "Measures.double", "double"), 8
    yield "later model", s.replace("tank : Model, handing", "tank : Tank, handing").replace(
        "  def capacity", "  abbrev Tank := Model\n  def capacity"), 8
    yield "notation", s.replace("  def capacity", '  local notation "limit₀" => (8 : Nat)\n  def capacity').replace(
        "capacity := 8", "capacity := limit₀"), 8
    yield "indented command", s.replace("  theorem", "    #check fill\n  theorem"), 8
    yield "two namespaces", s + "\n" + s[s.index("namespace CanalGate"):].replace("CanalGate", "South"), 8
    yield "different thresholds", s.replace("  def capacity := 8",
        "  namespace Limits\n  def capacity := 8\n  end Limits\n  section\n  open Limits").replace(
        "  theorem", "  end\n  def capacity := 10\n  theorem"), 10


adapter = """
open Lean CanalGate
run_meta do
  for (decl, text) in [(``CanalGate.fill, "Admit two measures of water."),
                       (``CanalGate.Action, "Requests for the gate.")] do
    unless (← findDocString? (← getEnv) decl) == some text do throwError "wrong documentation"
  let .inductInfo info ← getConstInfo ``CanalGate.Action | throwError "missing action type"
  unless info.ctors == [``CanalGate.Action.fill, ``CanalGate.Action.preview] do throwError "wrong order"
def summaryOf (o : Reglur.Outcome Model Reply Notice) :=
  let .level n := o.returned
  (n, o.model.water, o.announced.map fun | Notice.rose => "rose" | Notice.full => "full")
#eval IO.println (toJson ((List.range 12).flatMap fun w => (List.range 5).map fun n =>
  let m := Model.mk w
  [summaryOf (fill m n), summaryOf (perform m (.fill n)),
   summaryOf (preview m), summaryOf (perform m .preview)])).compress
"""


def outcomes(limit):
    for w, n in product(range(12), range(5)):
        final = w + 2*n
        fill = [final, [final, (["rose"] if n else []) + (["full"] if final >= 8 else [])]]
        preview = [w + 2, [w, ["full"] if w >= limit else []]]
        yield [fill, fill, preview, preview]


def compare(paths, case):
    label, source, expected = case
    positions = []
    if isinstance(expected, int):
        source += adapter
    for path in paths:
        ok, out = run(path, source)
        if isinstance(expected, str):
            assert not ok, label
            error = next(line for line in out.splitlines() if ": error" in line)
            assert re.search(expected, error, re.I), (label, error, expected)
            positions.append(error.split(":")[1:3])
        else:
            assert ok, (label, out[:600])
            if expected is not None:
                assert json.loads(out.splitlines()[-1]) == list(outcomes(expected)), label
    if positions:
        assert positions[0] == positions[1], (label, positions)


def decisions():
    source = """import ReglurSpec.Language
open ReglurSpec.Behaviour
def commands := rules_for% [blockCommand]
def visibility := rules_for% [blockScopes]
def boundary := rules_for% [commandBoundary]
def inputs := rules_for% [inputScope]
#guard inputs.permits ⟨true,true⟩ none
#guard inputs.permits ⟨true,false⟩ (some .close)
#guard inputs.permits ⟨false,true⟩ (some .ownCommand)
#guard inputs.permits ⟨false,false⟩ (some .ownCommand)
"""
    for owner, actions, command in product([None, "Gate", "Other"], [False, True],
            ["lean", "header", "clause", "action", "close", "fileEnd"]):
        issue = None
        if command in ("clause", "action", "close"):
            if not owner:
                issue = "outside"
            elif owner != "Gate":
                issue = "wrongNamespace"
            elif command == "clause" and actions:
                issue = "lateClause"
            elif command == "close" and not actions:
                issue = "empty"
        elif owner and command in ("header", "fileEnd"):
            issue = "nested" if command == "header" else "unclosed"
        state = f'some "{owner}"' if owner else "none"
        answer = f"(some .{issue})" if issue else "none"
        source += f'#guard commands.permits ⟨{state},{json.dumps(actions)},"Gate",.{command}⟩ {answer}\n'
    for term, scopes in dict(namedCases=".header", ordinaryDefinition=".ownCommand", clause=".eachAction",
                             actionBody=".ownCommand", actionInput=".ownCommand,.close",
                             model=".eachAction,.close", dispatch=".close").items():
        source += f"#guard visibility.permits .{term} [{scopes}]\n"
    for state, result in dict(noSteps="needStep", unfinished="needEnding", ended="nextCommand").items():
        source += f"#guard boundary.permits .{state} .{result}\n"
    for path in [os.pathsep.join(map(str, [reference, here.parent / ".lake/build/lib/lean"])),
                 here.parent / "independent/.lake/build/lib/lean"]:
        ok, out = run(path, source)
        assert ok, out[:600]
    return source.count("#guard")


if __name__ == "__main__":
    source = published()
    original = list(flume())
    corrected = sum((reason is None) != prediction for _, _, reason, prediction in original)
    valid = list(programs(source))
    cases = [(label, src, error) for label, src, error, _ in original] + valid + list(boundaries(source))
    with TemporaryDirectory() as directory, ThreadPoolExecutor(4) as pool:
        build(directory)
        list(pool.map(lambda case: compare((directory, reference), case), cases))
    print(f"Flume: {corrected} of {len(original)} first verdicts corrected. "
          f"Both compilers matched {len(cases)} programs, {len(valid)*240} direct and dispatched outcomes "
          f"and {decisions()} published decisions.")
