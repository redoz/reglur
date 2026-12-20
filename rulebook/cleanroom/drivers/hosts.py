"""Build standalone native drivers from a vocabulary and authored session methods."""
import json
import shutil

import codecgen
from methods import identifier, methods, native, spelling


def build(directory, file, session):
    cases = [{"name": a["name"], "fields": a["inputs"]} for a in file["actions"]]
    types = {**file["types"], "Call": {"choice": cases}}
    data = {**file, "types": types, "returned": {"ref": "Call"}}
    fingerprint = json.dumps(file["fingerprint"])
    outputs = {"Result": file["returned"]}
    cs = [f"internal static partial class Codec {{ const string Fingerprint = {fingerprint}; }}",
          "internal abstract partial class Driver {", *methods(file, "csharp")]
    mode = "thorough" if any(o["slow"] for o in file["observers"]) else "_thorough"
    rs = [f"const FINGERPRINT: &str = {fingerprint};", "trait Driver {", *methods(file, "rust"),
          "fn limit(&mut self, _: Option<std::time::Duration>) {} }",
          session.with_suffix(".rs").read_text(encoding="utf8"),
          f"fn report(world: &mut impl Driver, call: Call, {mode}: bool) -> Json {{",
          "let result = match call {"]
    cs.append("internal JsonNode? Invoke(Call call) => Codec.EncodeResult(call switch {")
    plain = all(not case["fields"] for case in cases)
    for case in cases:
        tag = spelling(case["name"], "csharp")
        args = [f"arg{i}" for i in range(len(case["fields"]))]
        fields = [f'{spelling(f["name"], "rust")}: {arg}' for f, arg in zip(case["fields"], args)]
        pattern = " { " + ", ".join(fields) + " }" if fields else ""
        rs.append(f'Call::{identifier(tag, "rust")}{pattern} => world.{spelling(case["name"], "rust")}({", ".join(args)}),')
        props = ", ".join("item." + spelling(f["name"], "csharp") for f in case["fields"])
        cs.append(f'Call.{tag}{" item" if props else ""} => {tag}({props}),')
    if plain:
        cs.append("_ => throw new JsonException(),")
    cs.append("});")
    rs.append("};")
    if file["announced"] is not None:
        outputs["Notice"] = file["announced"]
        cs.extend(["readonly System.Collections.Concurrent.ConcurrentQueue<JsonNode?> notices = new();",
                   f'protected void Announce({native(file["announced"], "csharp")} notice) => notices.Enqueue(Codec.EncodeNotice(notice));',
                   "internal JsonArray Drain() { var items = new JsonArray(); while (notices.TryDequeue(out var n)) items.Add(n); return items; }"])
        rs.append("let notices = world.announced().write();")
    else:
        cs.append("internal JsonArray Drain() => new();")
        rs.append("let notices = Json::Array(vec![]);")
    cs.append("internal JsonArray Observe(bool thorough) { var views = new JsonArray();")
    rs.append("let mut views = Vec::new();" if file["observers"] else "let views = Vec::new();")
    for i, observer in enumerate(sorted(file["observers"], key=lambda o: o["slow"])):
        outputs[f"View{i}"] = observer["view"]
        name = json.dumps(observer["shownAs"], ensure_ascii=False)
        guard = "if (thorough) " if observer["slow"] else ""
        cs.append(guard + f'views.Add(new JsonObject {{ ["observer"] = {name}, ["view"] = Codec.EncodeView{i}({spelling(observer["name"], "csharp")}()) }});')
        guard = "if thorough " if observer["slow"] else ""
        rs.append(guard + f'{{ views.push(object([("observer", Json::Text({name}.into())), ("view", world.{spelling(observer["name"], "rust")}().write())])); }}')
    cs.append("return views; } }")
    rs.append('object([("returned", result.write()), ("announced", notices), ("sightings", Json::Array(views))]) }')
    shutil.copy(session.with_suffix(".cs"), directory)
    return codecgen.build(directory, data, driver=(cs, rs, outputs))
