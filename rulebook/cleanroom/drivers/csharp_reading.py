"""First reading of driverNamespace, interfaceShape and Rust diagnostics, edition 349."""
import json


def lake(**changes):
    return dict(dict(reglur=1, rulebook="Lake", fingerprint="lake", types={},
                     actions=[dict(name="sample", inputs=[])], returned="nat",
                     announced=None, observers=[]), **changes)


def examples():
    # Assume REGLUR001 at the additional file, project settings before contents,
    # then the Rust order of JSON, header, interface, definitions and naming.
    for label, file, prediction in [
        ("plain", lake(), "ok"), ("broken", "{", "json"), ("empty", "", "json"),
        ("unreadable", None, "read"), ("array", [], "version"), ("missing", {}, "version"),
        ("future", {"reglur": 2}, "version"), ("boolean", lake(reglur=True), "version"),
        ("header", {"reglur": 1}, "types"), ("book", lake(rulebook=3), "rulebook"),
        ("fingerprint", lake(fingerprint=None), "fingerprint"),
        ("both", lake(fingerprint=2, rulebook=3, actions=None), "rulebook"),
        ("nothing", lake(actions=[]), "no actions"),
        ("inputs", lake(actions=[{}], returned=None), "actions"),
        ("return", lake(returned={"ref": "Depth"}, announced=False), "returned"),
        ("notice", lake(announced=False, observers=None), "announced"),
        ("observer", lake(observers=[{}]), "observers"),
        ("scalar", lake(observers=[dict(name="depth",shownAs="d",slow=False,view="nat")]), "ok"),
        ("definitions", lake(types={"Depth": {}}, returned=False), "returned"),
        ("duplicate", '{"reglur":1,"regl\\u0075r":2}', "json"),
        ("exponent", lake(extra=1.5), "json"), ("large", lake(extra=2**63), "json"),
        ("method", lake(actions=[dict(name="serve", inputs=[])]), "Serve"),
        ("method_type", lake(types={"bad-type":{"record":[]}}, actions=[dict(name="bad-action", inputs=[])]), "bad-type"),
        ("collision", lake(actions=[dict(name=n,inputs=[]) for n in ["loadBatch","load_batch","bad-action"]]), "bad-action"),
        ("cycle", lake(types={"Depth":{"record":[dict(name="more",type={"ref":"Depth"})]}},
                       actions=[]), "finite"),
    ]:
        yield label, file if file is None or isinstance(file,str) else json.dumps(file), prediction
