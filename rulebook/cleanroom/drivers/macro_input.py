"""Read a vocabulary in the diagnostic order of its target generator."""
import json

from declarations import rust_type_names
from generic import require_finite


def parse(text):
    def unique(pairs):
        obj = dict(pairs)
        if len(obj) != len(pairs):
            raise ValueError("duplicate key")
        return obj

    def non_integer(number):
        raise ValueError(f"expected integer, found {number}")

    def check(value, depth):
        if isinstance(value, (dict, list)):
            if depth >= 128:
                raise ValueError("nesting exceeds 128")
            if isinstance(value, dict):
                for key in value:
                    key.encode("utf8")
                value = value.values()
            for item in value:
                check(item, depth + 1)
        elif isinstance(value, str):
            value.encode("utf8")
        elif type(value) is int and not -(2**63) <= value < 2**63:
            raise ValueError("integer outside signed 64 bits")

    try:
        value = json.loads(text, object_pairs_hook=unique, parse_float=non_integer,
                           parse_constant=non_integer)
        check(value, 0)
        return value
    except (ValueError, RecursionError) as error:
        raise ValueError(f"invalid JSON: {error}") from error


def vocabulary(text, *, csharp=False):
    file = parse(text)
    if csharp and not isinstance(file, dict):
        raise ValueError("the file must be an object")
    if not isinstance(file, dict) or "reglur" not in file:
        raise ValueError("missing reglur entry")
    if type(file["reglur"]) is not int or file["reglur"] != 1:
        raise ValueError(f"unsupported vocabulary version {file['reglur']!r}; expected 1")

    def required(obj, key, at, kind=None):
        if not isinstance(obj, dict) or key not in obj:
            raise ValueError(f"missing {at}{key}")
        if kind and not isinstance(obj[key], kind):
            raise ValueError(f"{at}{key}: expected {kind.__name__}")
        return obj[key]

    types = required(file, "types", "", dict)

    def shape(t, at):
        if t in ("nat", "int", "string", "bool"):
            return
        if isinstance(t, dict) and len(t) == 1:
            [(tag, item)] = t.items()
            if tag in ("option", "list"):
                shape(item, at)
                if tag == "option" and isinstance(item, dict) and "option" in item:
                    raise ValueError(f"{at}: adjacent options")
                return
            if tag in ("handle", "ref") and isinstance(item, str):
                if tag == "ref" and not csharp and item not in types:
                    raise ValueError(f"{at}: unknown type {item!r}")
                return
        raise ValueError(f"{at}: unsupported type {t!r}")

    def entries(obj, key, at=""):
        for i, entry in enumerate(required(obj, key, at, list)):
            pos = f"{at}{key}[{i}]."
            required(entry, "name", pos, str)
            yield entry, pos

    def fields(obj, key, at):
        for field, pos in entries(obj, key, at):
            shape(required(field, "type", pos), pos + "type")

    def definitions():
        for name, body in types.items():
            pos = f"types.{name}."
            if isinstance(body, dict) and list(body) == ["record"]:
                fields(body, "record", pos)
            elif isinstance(body, dict) and list(body) == ["choice"]:
                for case, location in entries(body, "choice", pos):
                    fields(case, "fields", location)
            else:
                raise ValueError(f"types.{name}: expected a record or choice")

    if csharp:
        definitions()
        file.setdefault("announced", None)
    required(file, "rulebook", "", str)
    required(file, "fingerprint", "", str)
    for action, pos in entries(file, "actions"):
        fields(action, "inputs", pos)
    shape(required(file, "returned", ""), "returned")
    if required(file, "announced", "") is not None:
        shape(file["announced"], "announced")
    for observer, pos in entries(file, "observers"):
        if csharp:
            view = required(observer, "view", pos)
            shape(view, pos + "view")
            if not isinstance(view, dict) or "ref" not in view:
                raise ValueError(f"observer {observer['name']} must see a record")
        required(observer, "shownAs", pos, str)
        required(observer, "slow", pos, bool)
        if not csharp:
            shape(required(observer, "view", pos), pos + "view")
    if csharp:
        file["types"] = dict(sorted(types.items(), key=lambda pair: pair[0].encode("utf-16-be")))
        for t in references(file):
            while isinstance(t, dict) and ("option" in t or "list" in t):
                t = t.get("option", t.get("list"))
            if isinstance(t, dict) and "ref" in t and t["ref"] not in types:
                raise ValueError(f"unknown type {t['ref']!r}")
        for observer in file["observers"]:
            if "record" not in types[observer["view"]["ref"]]:
                raise ValueError(f"observer {observer['name']} must see a record")
    else:
        definitions()
    require_finite(types)
    if not csharp:
        rust_type_names(types)
    return file


def references(file):
    for action in file["actions"]:
        yield from (f["type"] for f in action["inputs"])
    for body in file["types"].values():
        yield from (f["type"] for f in body.get("record", []))
        for case in body.get("choice", []):
            yield from (f["type"] for f in case["fields"])
    yield from (o["view"] for o in file["observers"])
    yield file["returned"]
    yield file["announced"]
