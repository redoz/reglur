"""Vocabulary-only generator of native record and choice declarations."""
import json
import sys

from methods import OBJECT_MEMBERS, native, rust_scope, spelling, type_name
from generic import require_finite

RECORD_MEMBERS = OBJECT_MEMBERS | {"Clone", "EqualityContract", "PrintMembers", "Deconstruct"}


def distinct(names):
    seen = set()
    for name in names:
        if not name or name.endswith("?") or name in seen:
            raise ValueError(f"invalid or repeated name: {name!r}")
        seen.add(name)


def copy_types(types):
    """Only add a type once every field, including every alternative, is known Copy."""
    known = set()

    def copyable(t):
        while isinstance(t, dict) and "option" in t:
            t = t["option"]
        if isinstance(t, dict):
            return t.get("ref") in known
        return t in ("int", "nat", "bool")

    while True:
        before = len(known)
        for name, definition in types.items():
            groups = [definition["record"]] if "record" in definition else [
                case["fields"] for case in definition["choice"]]
            if all(copyable(field["type"]) for group in groups for field in group):
                known.add(name)
        if len(known) == before:
            return known


def recursive_edges(types):
    """A Vec already breaks a layout cycle. Option alone does not."""
    graph = {}
    for owner, definition in types.items():
        graph[owner] = set()
        groups = [definition["record"]] if "record" in definition else [
            case["fields"] for case in definition["choice"]]
        for group in groups:
            for field in group:
                t = field["type"]
                while isinstance(t, dict) and "option" in t:
                    t = t["option"]
                if isinstance(t, dict) and "ref" in t:
                    graph[owner].add(t["ref"])
    for start in graph:
        seen, pending = set(), [start]
        while pending:
            current = pending.pop()
            if current in seen:
                continue
            seen.add(current)
            for other in graph.get(current, ()):
                if other == start:
                    yield current, start
                pending.append(other)


def needs_initializer(name, fields):
    ref = {"ref": name}
    return len(fields) == 1 and fields[0]["type"] in (ref, {"option": ref})


def rust_type_names(types):
    if "Driver" in rust_scope(types, types=True):
        raise ValueError("reserved type Driver")
    for definition in types.values():
        if "record" in definition:
            rust_scope(f["name"] for f in definition["record"])
        elif "choice" in definition:
            cases = definition["choice"]
            rust_scope((c["name"] for c in cases), variant=True)
            for case in cases:
                rust_scope(f["name"] for f in case["fields"])


def declarations(file, target):
    cs = target == "csharp"
    types = file["types"]
    require_finite(types)
    if not cs:
        rust_type_names(types)
    copy = set() if cs else copy_types(types)
    boxed = {}
    if not cs:
        for owner, target_name in recursive_edges(types):
            boxed.setdefault(owner, set()).add(target_name)
    for action in file["actions"]:
        for field in action["inputs"]:
            native(field["type"], target, shadow=types)
    native(file["returned"], target, shadow=types)
    if file["announced"] is not None:
        native(file["announced"], target, shadow=types)

    def field_type(t):
        while isinstance(t, dict) and ("option" in t or "list" in t):
            t = t.get("option", t.get("list"))
        if isinstance(t, dict) and "ref" in t and t["ref"] not in types:
            raise ValueError(f"undefined type: {t['ref']}")

    def fields(owner, items, record=False, case=None):
        names = []
        for item in items:
            name = spelling(item["name"], target)
            if cs and name in RECORD_MEMBERS | {case or owner}:
                raise ValueError(f"reserved field {name} in {case or owner}")
            names.append(name)
        if cs:
            distinct(names)
        values = []
        for item, name in zip(items, names):
            field_type(item["type"])
            ty = native(item["type"], target, box=boxed.get(owner, ()), shadow=types)
            if cs:
                values.append(f"{ty} {name}")
            else:
                values.append(f"{'pub ' if record else ''}{name}: {ty}")
        return ", ".join(values)

    for name, definition in types.items():
        if cs and name in ("Driver", "Codec", "var"):
            raise ValueError(f"reserved type {name}")
        declared = type_name(name, target)
        if set(definition) not in ({"record"}, {"choice"}):
            raise ValueError(f"{name} must be a record or a choice")
        if not cs:
            if not name[0].isupper():
                yield "#[allow(non_camel_case_types)]"
            traits = "Debug, Clone, PartialEq, Eq" + (", Copy" if name in copy else "")
            yield f"#[derive({traits})]"
        if "record" in definition:
            params = fields(name, definition["record"], record=True)
            if cs and needs_initializer(name, definition["record"]):
                yield f"internal sealed record {declared} {{ public required {params} {{ get; init; }} }}"
            elif cs:
                yield f"internal sealed record {declared}({params});"
            else:
                yield f"pub struct {declared} {{ {params} }}"
            continue
        cases = definition["choice"]
        plain = all(not c["fields"] for c in cases)
        tags = []
        seen = set()
        for c in cases:
            tag = spelling(c["name"], target, variant=True)
            if cs and not plain and tag == name:
                tag += "Case"
            if tag in seen:
                raise ValueError(f"duplicate case {tag} in {name}")
            seen.add(tag)
            tags.append(tag)
        if cs and plain:
            yield f"internal enum {declared} {{ {', '.join(tags)} }}"
        elif cs:
            yield f"internal closed record {declared} {{"
            for case, tag in zip(cases, tags):
                if tag in RECORD_MEMBERS:
                    raise ValueError(f"reserved case {tag} in {name}")
                payload = fields(name, case["fields"], case=tag)
                params = f"({payload})" if payload else ""
                yield f"    internal sealed record {tag}{params} : {declared};"
            yield "}"
        else:
            yield f"pub enum {declared} {{"
            for case, tag in zip(cases, tags):
                payload = fields(name, case["fields"])
                yield f"    {tag}" + (f" {{ {payload} }}" if payload else "") + ","
            yield "}"


if __name__ == "__main__":
    print(*declarations(json.load(sys.stdin), sys.argv[1]), sep="\n")
