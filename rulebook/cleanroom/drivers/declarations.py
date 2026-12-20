"""Vocabulary-only generator of native record and choice declarations."""
import json
import sys

from methods import native, spelling

RUST_KEYWORDS = set("""
abstract as async await become box break const continue do dyn else enum extern false final fn
for gen if impl in let loop macro match mod move mut override priv pub ref return static struct
trait true try type typeof unsafe unsized use virtual where while yield
""".split())


def rust_identifier(name):
    if name in {"self", "Self", "crate", "super"}:
        return name + "_"
    return "r#" + name if name in RUST_KEYWORDS else name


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


def declarations(file, target):
    cs = target == "csharp"
    types = file["types"]
    if "Driver" in types:
        raise ValueError("Driver is reserved")
    copy = set() if cs else copy_types(types)
    boxed = {}
    if not cs:
        for owner, target_name in recursive_edges(types):
            boxed.setdefault(owner, set()).add(target_name)
    for action in file["actions"]:
        for field in action["inputs"]:
            native(field["type"], target)
    native(file["returned"], target)
    if file["announced"] is not None:
        native(file["announced"], target)

    def field_type(t):
        while isinstance(t, dict) and ("option" in t or "list" in t):
            t = t.get("option", t.get("list"))
        if isinstance(t, dict) and "ref" in t and t["ref"] not in types:
            raise ValueError(f"undefined type: {t['ref']}")

    def fields(owner, items, record=False):
        distinct(item["name"] for item in items)
        names = [spelling(item["name"], target) for item in items]
        if not cs:
            names = [rust_identifier(name) for name in names]
        distinct(names)
        values = []
        for item, name in zip(items, names):
            field_type(item["type"])
            ty = native(item["type"], target, box=boxed.get(owner, ()))
            if cs:
                values.append(f"{ty} {name}")
            else:
                values.append(f"{'pub ' if record else ''}{name}: {ty}")
        return ", ".join(values)

    for name, definition in types.items():
        if set(definition) not in ({"record"}, {"choice"}):
            raise ValueError(f"{name} must be a record or a choice")
        if not cs:
            traits = "Debug, Clone, PartialEq, Eq" + (", Copy" if name in copy else "")
            yield f"#[derive({traits})]"
        if "record" in definition:
            params = fields(name, definition["record"], record=True)
            if cs and needs_initializer(name, definition["record"]):
                yield f"internal sealed record {name} {{ public required {params} {{ get; init; }} }}"
            elif cs:
                yield f"internal sealed record {name}({params});"
            else:
                yield f"pub struct {name} {{ {params} }}"
            continue
        cases = definition["choice"]
        distinct(c["name"] for c in cases)
        tags = [spelling(c["name"], "csharp") for c in cases]
        distinct(tags)
        if cs and all(not c["fields"] for c in cases):
            yield f"internal enum {name} {{ {', '.join(tags)} }}"
        elif cs:
            tags = [tag + "Case" if tag == name else tag for tag in tags]
            distinct(tags)
            yield f"internal closed record {name} {{"
            for case, tag in zip(cases, tags):
                payload = fields(name, case["fields"])
                params = f"({payload})" if payload else ""
                yield f"    internal sealed record {tag}{params} : {name};"
            yield "}"
        else:
            yield f"pub enum {name} {{"
            for case, tag in zip(cases, tags):
                payload = fields(name, case["fields"])
                yield f"    {tag}" + (f" {{ {payload} }}" if payload else "") + ","
            yield "}"


if __name__ == "__main__":
    print(*declarations(json.load(sys.stdin), sys.argv[1]), sep="\n")
