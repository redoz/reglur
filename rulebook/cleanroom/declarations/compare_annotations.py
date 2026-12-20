"""Compare requirement declarations, executable selections and evidence links."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
import re
from annotation_reading import first_reading, conclusion, declaration
from compare import compile_source, here, paths, root


def variants(s):
    yield "grouped", s
    before = s.split("@[evidence")[0]
    for name, decl in {
        "implicit": 'def extra {x : Nat} (y : Nat) : Prop := x = y',
        "anonymous": 'def extra (_ _ : Nat) : Prop := True',
        "dependent": 'def extra (x : Nat) (y : Fin x) : Prop := y.val < x',
        "abbrev": 'abbrev extra (x y : Nat) : Prop := x = y',
        "opaque": 'opaque extra (x y : Nat) : Prop := x = y',
        "blank": 'def extra (x y : Nat) : Prop := x = y',
        "two roles": 'def extra (x y : Nat) : Prop := x = y',
        "undecidable declaration": 'def extra (x y : Nat) : Prop := ∀ n : Nat, n + x = n + y',
    }.items():
        attr = {"blank": 'rule "  "', "two roles": 'rule "A", transition "B"'}.get(name, 'rule "A"')
        text = before + f"@[{attr}]\n{decl}\n"
        yield name, text
        if name == "undecidable declaration":
            yield "undecidable selection", text + "def selected := rules_for% [extra]"
            yield "decision before duplicate", text + "def selected := rules_for% [extra, extra]"
            yield "decision at selection", text + """
local instance (x y : Nat) : Decidable (∀ n : Nat, n + x = n + y) :=
  if h : x = y then isTrue (by subst y; intro; rfl)
  else isFalse (fun all => h (by simpa using all 0))
def selected := rules_for% [extra]
#guard selected.permits 4 4 && !selected.permits 4 5"""
            yield "named decision only", text + """
local instance (x y : Nat) : Decidable (extra x y) :=
  if h : x = y then isTrue (by subst y; intro; rfl)
  else isFalse (fun all => h (by simpa using all 0))
def selected := rules_for% [extra]"""
    for name, proof in {
        "no targets": "theorem extra : True := trivial",
        "negation": "theorem extra : ¬ exactWeight 1 2 := by unfold exactWeight; decide",
        "disjunction": "theorem extra : exactWeight 1 1 ∨ False := .inl rfl",
        "assumption": "theorem extra : exactWeight 1 1 → True := fun _ => trivial",
        "implication": "theorem extra : True → exactWeight 1 1 := fun _ => rfl",
        "alias conclusion": "theorem extra : same 1 1 := rfl",
        "non theorem": "def extra : exactWeight 1 1 := rfl",
        "axiom": "theorem extra : exactWeight 1 1 := assumed",
    }.items():
        prefix = {"alias conclusion": "abbrev same := exactWeight\n",
                  "axiom": "axiom assumed : exactWeight 1 1\n"}.get(name, "")
        yield name, before + prefix + '@[evidence "Extra"]\n' + proof
    yield "duplicate illustration", s.replace("exactWeight, rises", "exactWeight, exactWeight")
    yield "proof term only", before + """theorem known : exactWeight 1 1 := rfl
@[evidence "Only the proof uses the rule"]
theorem extra : 1 = 1 := known"""
    yield "section parameter", before + """section
variable {α : Type}
@[rule "Identity"] def same (x y : α) : Prop := x = y
end"""
    yield "local rule", before + '@[local rule "Local"] def extra (x y : Nat) : Prop := x = y'
    yield "local law", before + '@[local invariant "Local"] def extra (x : Nat) : Prop := x = 0'
    yield "empty illustration", s.replace("illustrates [exactWeight, rises]", "illustrates []")
    for name, attr, body in [
        ("implicit law", 'invariant "A"', "{x : Nat} : Prop := x = 1"),
        ("strict", 'rule "A"', "⦃x : Nat⦄ (y : Nat) : Prop := x = y"),
        ("instance", 'transition "A"', "[x : Inhabited Nat] (y : Inhabited Nat) : Prop := x = y"),
        ("wrong result", 'rule "A"', "(x y : Nat) : Bool := x == y"),
        ("one input", 'rule "A"', "(x : Nat) : Prop := x = 0"),
        ("two views", 'invariant "A"', "(x y : Nat) : Prop := x = y"),
        ("different views", 'transition "A"', "(x : Nat) (y : String) : Prop := x = y.length"),
        ("dependent views", 'transition "A"', "(x : Nat) (y : Fin x) : Prop := y.val < x"),
        ("universe", 'invariant "A"', "(α : Type u) : Prop := α = α"),
        ("law title", 'transition ""', "(x y : Nat) : Prop := x = y"),
        ("second law", 'transition "A", transition "B"', "(x y : Nat) : Prop := x = y"),
        ("second rule", 'rule "A", rule "B"', "(x y : Nat) : Prop := x = y"),
        ("reverse roles", 'transition "A", rule "B"', "(x y : Nat) : Prop := x = y"),
        ("default reads input", 'rule "A"', "(x : Nat) (y : Nat := x) : Prop := x = y"),
        ("constant default", 'rule "A"', "(x : Nat) (y : Nat := 1) : Prop := x = y"),
    ]:
        yield name, before + f"@[{attr}]\ndef extra {body}"
    yield "second proof", s.replace('@[evidence "', '@[evidence "First", evidence "')
    yield "proof title", s.replace("Adding weight within capacity", "  ")
    yield "iff", before + '@[evidence "A"] theorem extra : exactWeight 1 1 ↔ exactWeight 1 1 := Iff.rfl'
    yield "indirect axiom", before + """axiom assumed : exactWeight 1 1
theorem helper : exactWeight 1 1 := assumed
@[evidence "A"] theorem extra : exactWeight 1 1 := helper"""
    yield "proof only", before + """@[invariant "Reflexive"]
def reflexive (v : Dial) : Prop := ∀ n : Nat, n + v.grams = n + v.grams
@[evidence "All values"] theorem holds (v : Dial) : reflexive v := fun _ => rfl"""
    yield "mixed rules", s.replace("def answers", """@[rule "Other"]
def other (x : Nat) (answer : Bool) : Prop := answer = (x == 0)
def answers""").replace("rules_for% [exactWeight]", "rules_for% [exactWeight, other]")
    yield "observer expression", s.replace("laws_for% dial", "laws_for% (id dial)")
    yield "unregistered observer", s.replace("@[observer] def dial", "def dial")
    yield "alias views", s.replace('@[transition', 'abbrev Pointer := Dial\n@[transition').replace(
        "(before after : Dial)", "(before : Dial) (after : Pointer)")
    yield "wrong observer", s.replace("laws_for% dial", "laws_for% true")
    yield "mismatched view", s.replace("declare_rulebook", """@[invariant "Wrong view"]
def zero (n : Nat) : Prop := n = 0
declare_rulebook""").replace("[rises, inRange]", "[zero]")
    yield "no law decision", s.replace("declare_rulebook", """@[invariant "Every weight"]
def every (d : Dial) : Prop := ∀ n : Nat, n ≤ d.grams
declare_rulebook""").replace("[rises, inRange]", "[every]")
    yield "no decoder", s.replace("Lean.FromJson, ", "")
    yield "wrong law tag", s.replace("[rises, inRange]", "[exactWeight]")
    yield "wrong rule tag", s.replace("rules_for% [exactWeight]", "rules_for% [rises]")
    yield "duplicate laws", s.replace("[rises, inRange]", "[rises, Scale.rises]")
    yield "duplicate rules", s.replace("rules_for% [exactWeight]", "rules_for% [exactWeight, Scale.exactWeight]")
    yield "empty laws", s.replace("[rises, inRange]", "[]")
    yield "empty rules", s.replace("rules_for% [exactWeight]", "rules_for% []")
    yield "bad target", s.replace("exactWeight, rises", "exactWeight, answers")
    yield "wrong order", s.replace('scenario "Weigh ten grams", illustrates [exactWeight, rises]',
                                   'illustrates [rises], scenario "Weigh ten grams"')
    yield "second illustration", s.replace("illustrates [exactWeight, rises]", "illustrates [rises], illustrates [inRange]")
    outside = s.replace("namespace Scale", '@[rule "Outside"] def external (x y : Nat) : Prop := x = y\nnamespace Scale')
    yield "external target", outside.replace("exactWeight, rises", "external, rises")
    yield "external proof", outside.replace("def answers", """@[evidence "Outside only"]
theorem externalOnly : external 1 1 := rfl
@[evidence "Mixed"]
theorem mixed : external 1 1 ∧ exactWeight 1 1 := ⟨rfl, rfl⟩
def answers""")


adapter = """
open Scale Lean
def sample (n : Nat) := [("scale", Json.mkObj [("grams", toJson n)])]
def verdicts (a b : Nat) := rulebook.laws.map fun law =>
  (law.check ⟨none,.null,.null,sample a,sample b⟩).toOption.join
#eval IO.println (Json.mkObj [
  ("catalog", (Json.parse rulebook.catalog).toOption.get!),
  ("sources", toJson (rulebook.laws.map fun law => (law.title, law.source.map Name.toString))),
  ("decisions", toJson ([0,10,100,101].flatMap fun a => [0,10,100,101].map fun b =>
    (answers.permits a b, verdicts a b)))]).compress
"""

accepted = {key for key, value in first_reading.items() if value} | {
    "duplicate illustration", "constant default", "proof only", "observer expression",
    "unregistered observer", "alias views", "external proof", "decision at selection"}

reasons = {
    "opaque": "definition", "non theorem": "theorem", "different views": "same view type",
    "dependent views": "same view type|fixed", "local law": "local|global", "local rule": "local|global",
    "wrong rule tag": "tagged|annotation", "wrong law tag": "tagged|annotation",
    **{key: "already" for key in ["second rule", "second law", "second proof", "two roles", "reverse roles"]},
    **{key: "fixed" for key in ["dependent", "universe", "default reads input"]},
    **{key: "title" for key in ["blank", "law title", "proof title"]},
    **{key: "identifier" for key in ["empty rules", "empty laws", "empty illustration"]},
    **{key: "explicit|Prop" for key in ["implicit", "implicit law", "strict", "instance", "section parameter",
                                         "one input", "two views", "wrong result"]},
    "undecidable selection": "synthesize", "decision before duplicate": "synthesize",
    "named decision only": "synthesize", "proof term only": "conclude",
    "no law decision": "synthesize", "no decoder": "synthesize|FromJson",
    "duplicate laws": "already", "duplicate rules": "already", "mixed rules": "same input",
    "mismatched view": "observer", "wrong observer": "Reglur.Observer", "bad target": "rule or law",
    "external target": "outside", "second illustration": "already", "wrong order": "after",
    "axiom": "assumed|axiom", "indirect axiom": "assumed|axiom",
    **{key: "conclude" for key in ["no targets", "assumption", "negation", "disjunction", "iff", "alias conclusion"]},
}


def check(case):
    name, src = case
    results = []
    full = name in accepted and "declare_rulebook" in src
    for path in paths:
        ok, out = compile_source(src + (adapter if full else ""), path)
        if ok != (name in accepted) or "PANIC" in out:
            raise ValueError((name, path, out[:420]))
        if full:
            results.append(json.loads(out.splitlines()[-1]))
        elif not ok:
            error = next((l for l in out.splitlines() if "error" in l), "")
            if not re.search(reasons[name], error, re.I):
                raise ValueError((name, path, error))
            position = error.split(":")[1:3]
            if len(position) != 2 or not all(n.isdigit() for n in position):
                raise ValueError(error)
            results.append(position)
    if results and results[0] != results[1]:
        raise ValueError((name, results))
    if full:
        data = results[0]
        targets = {item["name"]: item["targets"] for item in data["catalog"] if "targets" in item}
        pair = ("and", ("rises",), ("inRange",))
        proof = ("forall", "fits", ("let", "next", ("and", ("inRange",), pair)))
        assert targets["addition"] == ["Scale." + n for n in conclusion(proof)]
        assert "externalOnly" not in targets
        if name == "external proof":
            assert targets["mixed"] == ["Scale.exactWeight"]
        assert targets["weigh"] == ["Scale.exactWeight", "Scale." + (
            "exactWeight" if name == "duplicate illustration" else "rises")]
        assert [x[1] for x in data["sources"]] == ["Scale.rises", "Scale.inRange"]
        values = [0, 10, 100, 101]
        assert data["decisions"] == [[a == b, [a <= b, b <= 100]] for a in values for b in values]
    return name in accepted


def published():
    html = (root / "rulebook/reglur.html").read_text(encoding="utf8")
    entries = json.loads(html.split('id="book">')[1].split("</script>")[0])["catalog"]
    [entry] = [e for e in entries if e["id"] == "ReglurSpec.Evidence.publishedProof"]
    [source] = re.findall(r"```lean\n(.*?)\n```", entry["description"], re.S)
    if source != (here / "Scale.lean").read_text(encoding="utf8").strip():
        raise ValueError("republish Scale")
    return source


def check_shapes():
    tests = []
    for kind, role in [("rule", "decision"), ("invariant", "state"), ("transition", "change")]:
        for count in range(4):
            for explicit, fixed, prop, same in [(True, True, True, True), (False, True, True, True),
                                                (True, False, True, True), (True, True, False, True),
                                                (True, True, True, False)]:
                args = [("Dial" if i == 0 or same else "Nat", explicit, fixed) for i in range(count)]
                valid = declaration(kind, "Title", args, "Prop" if prop else "Bool")
                flags = ", ".join(json.dumps(x) for x in [explicit, fixed, prop, same])
                shape = f'⟨.{role}, "Title", {count}, {flags}⟩'
                tests.append(f"#guard decide (predicateShape {shape} {json.dumps(valid)})")
    text = """import ReglurSpec.Language
import ReglurSpec.Evidence
open ReglurSpec.Authoring
local instance (s : PredicateShape) (b : Bool) : Decidable (predicateShape s b) := by
  unfold predicateShape; infer_instance
open ReglurSpec.Evidence
def within := Claim.requirement `Scale.inRange
def outside := Claim.requirement `Elsewhere.rises
example : publishedProof (`Scale, .implication within outside) none := by unfold publishedProof; decide
example : publishedProof (`Scale, .both within (.both outside within))
    (some [`Scale.inRange, `Scale.inRange]) := by unfold publishedProof; decide
""" + "\n".join(tests)
    ok, out = compile_source(text, os.pathsep.join(map(str, [paths[0], root / "rulebook/.lake/build/lib/lean"])))
    if not ok:
        raise ValueError(out[:450])
    print(f"Published rules matched {len(tests)} predicate shapes and two proof projections")


if __name__ == "__main__":
    check_shapes()
    with ThreadPoolExecutor(4) as pool:
        results = list(pool.map(check, variants(published())))
    print(f"Scale: {sum(results)} accepted and {results.count(False)} rejected at matching source positions")
