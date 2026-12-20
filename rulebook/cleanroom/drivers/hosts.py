"""Build standalone native drivers from a vocabulary and authored session methods."""
import json
import shutil

import codecgen
from integration import exports
from methods import methods, native, spelling


def generate(file, *, rust_only=False, csharp_only=False):
    cases = [{"name": a["name"], "fields": a["inputs"]} for a in file["actions"]]
    types = {**file["types"], "Call": {"choice": cases}}
    data = {**file, "types": types, "returned": {"ref": "Call"}}
    fingerprint = json.dumps(file["fingerprint"], ensure_ascii=csharp_only)
    outputs = {"Result": file["returned"]}
    cs = [] if rust_only else ["internal abstract partial class Driver {",
          f"public const string Fingerprint = {fingerprint};", *methods(file, "csharp")]
    mode = "thorough" if any(o["slow"] for o in file["observers"]) else "_thorough"
    rs = [] if csharp_only else [f"pub const FINGERPRINT: &str = {fingerprint};", "pub trait Driver {", *methods(file, "rust"),
          "fn limit(&mut self, _: Option<std::time::Duration>) {} }",
          f"fn report(world: &mut impl Driver, call: Call, {mode}: bool) -> reglur_driver::Performed {{",
          "let result = match call {"]
    if not cases and not csharp_only:
        raise ValueError("no actions")
    cs.append("internal JsonNode? Invoke(Call call) => Codec.EncodeResult(call switch {")
    plain = all(not case["fields"] for case in cases)
    for i, case in enumerate(cases):
        if not csharp_only:
            tag = spelling(case["name"], "rust", variant=True)
            args = [f"arg{i}" for i in range(len(case["fields"]))]
            fields = [f'{spelling(f["name"], "rust")}: {arg}' for f, arg in zip(case["fields"], args)]
            pattern = " { " + ", ".join(fields) + " }" if fields else ""
            rs.append(f'Call::{tag}{pattern} => world.{spelling(case["name"], "rust")}({", ".join(args)}),')
        if rust_only:
            continue
        tag = spelling(case["name"], "csharp")
        props = ", ".join(f"item.Arg{j}" for j in range(len(case["fields"])))
        cs.append(f'Call.Step{i}{" item" if props else ""} => {tag}({props}),')
    if plain:
        cs.append("_ => throw new JsonException(),")
    cs.append("});")
    rs.append("};")
    if file["announced"] is not None:
        outputs["Notice"] = file["announced"]
        if not rust_only:
            cs.extend(["readonly System.Collections.Concurrent.ConcurrentQueue<JsonNode?> notices = new();",
                   f'protected void Announce({native(file["announced"], "csharp")} notice) => notices.Enqueue(Codec.EncodeNotice(notice));',
                   "internal JsonArray Drain() { var items = new JsonArray(); while (notices.TryDequeue(out var n)) items.Add(n); return items; }"])
        rs.append("let notices = world.announced().iter().map(reglur_driver::Codec::write).collect();")
    else:
        cs.append("internal JsonArray Drain() => new();")
        rs.append("let notices = vec![];")
    cs.append("internal JsonArray Observe(bool thorough) { var views = new JsonArray();")
    rs.append("let mut views = Vec::new();" if file["observers"] else "let views = Vec::new();")
    for i, observer in enumerate(sorted(file["observers"], key=lambda o: o["slow"])):
        outputs[f"View{i}"] = observer["view"]
        name = json.dumps(observer["shownAs"], ensure_ascii=csharp_only)
        guard = "if (thorough) " if observer["slow"] else ""
        if not rust_only:
            cs.append(guard + f'views.Add(new JsonObject {{ ["observer"] = {name}, ["view"] = Codec.EncodeView{i}({spelling(observer["name"], "csharp")}()) }});')
        if not csharp_only:
            guard = "if thorough " if observer["slow"] else ""
            rs.append(guard + f'{{ views.push(reglur_driver::Sighting {{observer: {name}.into(), view: world.{spelling(observer["name"], "rust")}().write()}}); }}')
    cs.append("return views; } }")
    rs.append("""reglur_driver::Performed {returned: result.write(), announced: notices, sightings: views} }
struct Adapter<D>(D);
impl<D: Driver> reglur_driver::Session for Adapter<D> {
    fn perform(&mut self, action: &reglur_driver::Json, thorough: bool, limit: Option<std::time::Duration>)
        -> std::result::Result<reglur_driver::Performed, String> {
        self.0.limit(limit);
        Ok(report(&mut self.0, Call::read(action)?, thorough))
    }
}
pub fn session<D: Driver>(driver: D) -> impl reglur_driver::Session { Adapter(driver) }
pub fn serve<D: Driver>(mut start: impl FnMut(&reglur_driver::Run) -> D) -> std::process::ExitCode {
    reglur_driver::serve(FINGERPRINT, move |run| session(start(run)))
}""")
    return data, cs, rs, outputs


def rust_module(file, data, rs):
    return "\n".join(["mod generated {", "use reglur_driver::Codec as _;",
                      *codecgen.rust(data, module=True), *rs, "}",
                      "pub use generated::{" + ", ".join(sorted(exports(file))) + "};"])


def build(directory, file, session):
    data, cs, rs, outputs = generate(file)
    shutil.copy(session.with_suffix(".cs"), directory)
    dotnet = codecgen.build_csharp(directory, data, driver=(cs, outputs))
    runtime = codecgen.runtime(directory)
    source = rust_module(file, data, rs) + "\n" + session.with_suffix(".rs").read_text(encoding="utf8")
    return [dotnet, codecgen.build_rust(directory, source, ["--extern", f"reglur_driver={runtime}"])]


if __name__ == "__main__":
    import sys
    from pathlib import Path
    from macro_input import vocabulary

    path = Path(sys.argv[1])
    try:
        text = path.read_bytes().decode("utf8")
    except (OSError, UnicodeError) as error:
        sys.exit(f"cannot read {path}: {error}")
    try:
        file = vocabulary(text)
        data, _, rs, _ = generate(file, rust_only=True)
        print(rust_module(file, data, rs))
    except ValueError as error:
        sys.exit(f"cannot use {path}: {error}")
