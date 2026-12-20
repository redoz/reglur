"""Compile Pressroom twice and compare model JSON, law decoding and replay."""
from concurrent.futures import ThreadPoolExecutor
from itertools import product
import json
import os
import re
from compare import compile_source, here, paths, root
from identity_reading import issue_matches, model_handle, model_own


def published():
    html = (root / "rulebook/reglur.html").read_text(encoding="utf8")
    catalog = json.loads(html.split('id="book">')[1].split("</script>")[0])["catalog"]
    [entry] = [e for e in catalog if e["id"] == "ReglurSpec.Execution.Identity.modelMarker"]
    [src] = re.findall(r"```lean\n(.*?)\n```", entry["description"], re.S)
    assert src == (here / "Pressroom.lean").read_text(encoding="utf8").strip()
    return src


def handle(i, kind="pass"):
    return {"$handle": {"kind": kind, "index": i}}


def own(text, kind="journalist"):
    return {"$own": {"kind": kind, "text": text}}


samples = [None, False, True, 0, -1, 0.5, 2**70, "", "P7", "Ada-r", "?pass-0", "(a new pass)", [], {}]


def values():
    yield from samples
    for tag, key, kind, value in [("$handle", "index", "pass", 0), ("$own", "text", "journalist", "Ada")]:
        for item in samples:
            yield {tag: item}
            yield {tag: {"kind": kind, key: item}}
            yield {tag: {"kind": item, key: value}}
        body = {"kind": kind, key: value}
        yield {tag: {key: value}}
        yield {tag: {"kind": kind}}
        yield {tag: {**body, "extra": False}}
        yield {tag: body, "extra": True}
        yield {tag: body, "nested": [own("Ada"), handle(9)]}
    yield {"$handle": handle(4)["$handle"], "$own": own("A")["$own"]}
    yield [handle(0), own(""), handle(1), own("Ada-r"), handle(1, "other")]


def recognise(j):
    if not isinstance(j, dict) or len(j) != 1:
        return None
    tag, body = next(iter(j.items()))
    if not isinstance(body, dict) or len(body) != 2 or not isinstance(body.get("kind"), str):
        return None
    if tag == "$handle" and model_handle(body.get("index")):
        return [body["kind"], body["index"]]
    if tag == "$own" and model_own(body.get("text")):
        return body["text"]
    return None


def substitute(j, run):
    marker = recognise(j)
    if isinstance(marker, list):
        kind, i = marker
        return "P7" if marker == ["pass", 0] else f"?{kind}-{i}"
    if isinstance(marker, str):
        return marker + "-" + run if run else marker
    if isinstance(j, list):
        return [substitute(x, run) for x in j]
    if isinstance(j, dict):
        return {k: substitute(v, run) for k, v in j.items()}
    return j


def report(serial, holder):
    return {"serial": serial, "holder": holder, "note": "Ada"}


def literal(value):
    return json.dumps(json.dumps(value, ensure_ascii=False), ensure_ascii=False)


PROGRAM = r"""
open Lean Reglur Pressroom
def answer (result notices views : Json) : Json :=
  Json.mkObj [("performed", Json.mkObj [("returned",result), ("announced",notices), ("sightings",views)])]

def acceptsReply (names : Names) (r n : Json) (views : List (String × Json)) (reply : Json) : Bool :=
  match checkAnswer names r n views reply with
  | .ok (_, none) => true
  | _ => false

#eval show IO Unit from do
  let values ← IO.ofExcept ((Json.parse VALUES).bind Json.getArr?)
  let replies ← IO.ofExcept ((Json.parse REPLIES).bind Json.getArr?)
  let bound : Names := [(("pass",0),"P7")]
  let data := values.map fun v =>
    let h := (fromJson? (α := Handle "pass") v).toOption
    let o := (fromJson? (α := OwnName "journalist") v).toOption
    Json.arr #[toJson (handleIn v), toJson (ownNameIn v), toJson (h.map Handle.index),
      toJson (o.map OwnName.text), bound.fill Names.neverNamed (markOwnNames "r" v),
      bound.fill Names.neverNamed (markOwnNames "" v), toJson (v.getStr?.toOption.map (hash · |>.toNat))]
  let step : Step Action := ⟨[.issue ⟨"Ada"⟩], true⟩
  let (req,r,n,m) := rulebook.foresee ⟨{},[]⟩ step [0] "r"
  let next : Step Action := ⟨[.inspectPass ⟨0,⟨"Ada"⟩,"Ada"⟩],true⟩
  let (inspectReq,_,_,_) := rulebook.foresee ⟨m,bound⟩ next [0] "r"
  let accepted := replies.map fun reply =>
    acceptsReply [] r n [] (answer (reply.getObjValD "returned") (reply.getObjValD "announced") (.arr #[]))
  let serial := toJson (0 : Handle "pass")
  let cases := values.map fun actual =>
    let names : Names := [(("pass",1),"(a new pass)")]
    let sight := Json.mkObj [("observer","serial"),("view",actual)]
    let notice := Json.arr #[actual]
    [acceptsReply names serial .null [] (answer actual .null (.arr #[])),
     acceptsReply names .null (.arr #[serial]) [] (answer .null notice (.arr #[])),
     acceptsReply names .null .null [("serial",serial)] (answer .null .null (.arr #[sight]))]
  let group : Step Action := ⟨[.issue ⟨"Ada"⟩, .issue ⟨"Ada"⟩],true⟩
  let mut pairs := #[]
  for a in values do
    for b in values do
      let pass := fun x => Json.mkObj [("serial", x), ("holder","Ada"), ("note","Ada")]
      let reply := Json.mkObj [("performedTogether",Json.mkObj [
        ("returned",.arr #[pass a, pass b]), ("sightings",.arr #[])])]
      let ways ← IO.ofExcept (rulebook.waysTogether ⟨{},[]⟩ group reply)
      pairs := pairs.push (!ways.isEmpty)
  let learned := Names.learn [] (toJson ([0,1,2,3,4] : List (Handle "pass")))
    (.arr #[.null,"A","A","B"])
  let ordered := Names.learn [] (Json.mkObj [("z",serial), ("a",.arr #[serial])])
    (Json.mkObj [("z","last"), ("a",.arr #["first"])])
  let examples ← IO.ofExcept rulebook.examples
  IO.println (Json.arr #[.arr data,req,r,n,inspectReq,bound.fill Names.neverNamed inspectReq,
    toJson accepted,toJson cases,toJson pairs,toJson learned,toJson ordered,toJson examples]).compress
"""

RULES = r"""
open Lean ReglurSpec.Execution.Identity
def markers := rules_for% [modelMarker]
def decoders := rules_for% [decodedIdentity]
def driverNames := rules_for% [reportedIdentity]
def discovery := rules_for% [learnedNames]
def encode : Marker → Json
  | .handle k i => toJson (k,i)
  | .own _ t => toJson t
#eval show IO Unit from do
  let values ← IO.ofExcept ((Json.parse VALUES).bind Json.getArr?)
  let observations : List (Option Json) := [some .null,some "A",some "A",some "B",none]
  let occurrences := observations.zipIdx.map fun (v,i) => Occurrence.mk "pass" i v
  unless discovery.permits ⟨[],occurrences⟩ [(("pass",3),"B"),(("pass",1),"A")] do
    throw (IO.userError "unexpected name discovery")
  let data := values.map fun v =>
    let m := recognised v
    let h := decoded ⟨.handle "pass", v⟩
    let o := decoded ⟨.own "journalist", v⟩
    let report : ReportedIdentity := ⟨.handle "pass" 0,"r",[(("pass",1),"(a new pass)")],v⟩
    let holder : ReportedIdentity := ⟨.own "journalist" "Ada","r",[],v⟩
    Json.arr #[toJson (m.map encode),toJson (h.map encode),toJson (o.map encode),
      toJson (driverNames.permits report true),toJson (driverNames.permits holder true),
      toJson (markers.permits v m && decoders.permits ⟨.handle "pass", v⟩ h &&
        decoders.permits ⟨.own "journalist", v⟩ o)]
  IO.println (toJson data).compress
"""


def evaluate(src, path):
    ok, output = compile_source(src, path)
    if not ok:
        raise ValueError(output[:1200])
    return json.loads(output.splitlines()[-1])


def compare(path, src, inputs, reports):
    program = PROGRAM.replace("VALUES", literal(inputs)).replace("REPLIES", literal(reports))
    result = evaluate(src + "\n" + program, path)
    search = os.pathsep.join(map(str, [path, root / "rulebook/.lake/build/lib/lean"])) if path == paths[0] else path
    rules = evaluate("import ReglurSpec.Lockers\n" + RULES.replace("VALUES", literal(inputs)), search)
    data, req, returned, notices, inspect, sent, accepted, positions, pairs, learned, ordered, examples = result
    assert req["perform"]["action"] == {"issue": {"holder": "Ada-r"}}
    assert returned == report(handle(0), "Ada-r") and notices == [handle(0)]
    assert inspect["perform"]["action"] == {"inspectPass": {"pass": returned}}
    assert sent == substitute(inspect, "r")
    assert learned == [[["pass", 3], "B"], [["pass", 1], "A"]]
    assert ordered == [[["pass", 0], "first"]]
    for v, row, verdict, positions_for_v in zip(inputs, data, rules, positions, strict=True):
        marker = recognise(v)
        handle_key = marker if isinstance(marker, list) else None
        text = marker if isinstance(marker, str) else None
        hashed = row[-1]
        assert (hashed is not None) == isinstance(v, str)
        index = handle_key[1] if handle_key and handle_key[0] == "pass" else hashed
        holder = text if text is not None and v["$own"]["kind"] == "journalist" else v if isinstance(v, str) else None
        assert row[:-1] == [handle_key, text, index, holder, substitute(v, "r"), substitute(v, "")], (v, row)
        valid = isinstance(v, str) and v != "(a new pass)"
        assert verdict == [marker, ["pass", index] if index is not None else None, holder,
                           valid, v == "Ada-r", True], (v, verdict)
        assert positions_for_v == [valid]*3, (v, positions_for_v)
    assert accepted == [issue_matches(r["returned"], r["announced"], "r") for r in reports]
    assert pairs == [isinstance(a, str) and isinstance(b, str) and a != b for a, b in product(inputs, repeat=2)]
    first, second = examples[0]["steps"]
    assert first["response"] == report(handle(0), own("Ada"))
    assert json.loads(second["text"]) == {"inspectPass": {"pass": report(0, "Ada")}}
    return result


if __name__ == "__main__":
    src = published()
    inputs = list(values())
    reports = [{"returned": report(serial, holder), "announced": notices}
               for serial in samples + [handle(0)] for holder in samples + [own("Ada")]
               for notices in [None, [], [serial], ["P7"]]]
    with ThreadPoolExecutor(2) as pool:
        a, b = pool.map(lambda path: compare(path, src, inputs, reports), paths)
    assert a == b
    print(f"Pressroom: {len(inputs)} identity values, {len(reports)} reports, {3*len(inputs)} binding checks "
          f"and {len(inputs)**2} concurrent pairs matched both compilers and the edition")
