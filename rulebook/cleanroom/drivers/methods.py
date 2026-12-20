"""Generate driver method declarations from vocabulary JSON alone."""
import json
import sys
import unicodedata

CSHARP_KEYWORDS = set("""
abstract as base bool break byte case catch char checked class const continue decimal default
delegate do double else enum event explicit extern false finally fixed float for foreach goto if
implicit in int interface internal is lock long namespace new null object operator out override
params private protected public readonly ref return sbyte sealed short sizeof stackalloc static
string struct switch this throw true try typeof uint ulong unchecked unsafe ushort using virtual
void volatile while __arglist __makeref __reftype __refvalue
""".split())

OBJECT_MEMBERS = {"Equals", "ReferenceEquals", "GetHashCode", "GetType", "ToString",
                  "MemberwiseClone", "Finalize"}

RUST_KEYWORDS = set("""
abstract as async await become box break const continue do dyn else enum extern false final fn
for gen if impl in let loop macro match mod move mut override priv pub ref return static struct
trait true try type typeof unsafe unsized use virtual where while yield
""".split())


def validate(name, target):
    def allowed(c):
        cat = unicodedata.category(c)
        return c == "_" or cat.startswith("L") or cat in ("Nl", "Mn", "Mc", "Nd")

    if (not name.isidentifier() or not unicodedata.is_normalized("NFC", name) or
            not all(map(allowed, name)) or (target == "rust" and name == "_") or
            (target == "csharp" and any(ord(c) > 0xffff for c in name))):
        raise ValueError(f"invalid identifier: {name!r}")


def identifier(name, target):
    validate(name, target)
    if target == "csharp":
        return "@" + name if name in CSHARP_KEYWORDS else name
    if name in {"self", "Self", "crate", "super"}:
        return name + "_"
    return "r#" + name if name in RUST_KEYWORDS else name


def csharp_type(name):
    return "@" + name if name in CSHARP_KEYWORDS or name in {"record", "file", "required", "scoped"} else name


def type_name(name, target):
    if target == "csharp":
        validate(name, target)
        return csharp_type(name)
    return identifier(name, target)


def spelling(name, target, *, variant=False):
    validate(name, target)
    if target == "rust" and not variant:
        parts = []
        for i, char in enumerate(name):
            prev = name[i-1] if i else ""
            if char.isupper() and (prev.islower() or prev.isdecimal() or
                                   prev.isupper() and name[i+1:i+2].islower()):
                parts.append("_")
            parts.append(char.lower())
        return identifier("".join(parts), target)
    return identifier("".join(word[:1].upper() + word[1:] for word in name.split("_")), target)


def native(t, target, *, box=(), shadow=()):
    cs = target == "csharp"
    def builtin(name):
        if cs or name not in shadow:
            return name
        module = {"String": "string", "Vec": "vec", "Option": "option", "Box": "boxed"}.get(name, "primitive")
        return f"::std::{module}::{name}"

    if isinstance(t, str):
        return builtin({"nat": "int" if cs else "u32", "int": "int" if cs else "i32",
                        "bool": "bool", "string": "string" if cs else "String"}[t])
    [(kind, value)] = t.items()
    if kind == "ref":
        # A known C# definition checks its own name in declaration order.
        name = csharp_type(value) if cs and value in shadow else type_name(value, target)
        return f"{builtin('Box')}<{name}>" if value in box else name
    if kind == "handle":
        return native("string", target, shadow=shadow)
    if kind not in ("list", "option"):
        raise ValueError(f"unknown type shape: {kind}")
    if kind == "option" and isinstance(value, dict) and "option" in value:
        raise ValueError("adjacent options cannot distinguish absent values")
    inner = native(value, target, box=box if kind == "option" else (), shadow=shadow)
    if kind == "list":
        return f"IReadOnlyList<{inner}>" if cs else f"{builtin('Vec')}<{inner}>"
    return f"{inner}?" if cs else f"{builtin('Option')}<{inner}>"


def rust_scope(names, *, variant=False, types=False, reserved=()):
    originals = list(names)
    converted = []
    for original in originals:
        try:
            converted.append(type_name(original, "rust") if types else
                             spelling(original, "rust", variant=variant))
        except ValueError as error:
            raise ValueError(f"invalid Rust identifier: {original!r}") from error
    seen = {}
    for source, name in zip([*originals, *reserved], [*converted, *reserved]):
        if name in seen:
            raise ValueError(f"{seen[name]!r} and {source!r} both map to `{name}`")
        seen[name] = source
    return converted


def csharp_method_names(file):
    reserved = OBJECT_MEMBERS | {"Driver", "Serve", "Cancellation", "Fingerprint",
                                 "AskObservers", "BindAction", "TakeAnnounced"}
    if file["announced"] is not None:
        reserved.add("Announce")
    seen = {}
    for entry in file["actions"] + file["observers"]:
        original = entry["name"]
        name = spelling(original, "csharp")
        if name in reserved:
            raise ValueError(f"{original!r} generates reserved method {name}")
        if name in seen:
            raise ValueError(f"{seen[name]!r} and {original!r} generate duplicate method {name}")
        seen[name] = original
    return list(seen)


def methods(file, target):
    entries = file["actions"] + file["observers"]
    if target == "csharp":
        names = csharp_method_names(file)
    else:
        host = ["limit"] if file["announced"] is None else ["announced", "limit"]
        names = rust_scope((entry["name"] for entry in entries), reserved=host)
    for entry, name in zip(entries, names):
        result = native(entry.get("view", file["returned"]), target, shadow=file["types"])
        fields = entry.get("inputs", [])
        keys = ([identifier(f["name"], target) for f in fields] if target == "csharp"
                else rust_scope(f["name"] for f in fields))
        inputs = [(key, native(field["type"], target, shadow=file["types"]))
                  for key, field in zip(keys, fields)]
        if target == "csharp":
            seen = set()
            for key in keys:
                if key in seen:
                    raise ValueError(f"duplicate parameter {key} in {name}")
                seen.add(key)
            args = ", ".join(f"{t} {key}" for key, t in inputs)
            yield f"protected abstract {result} {name}({args});"
        else:
            args = "".join(f", {key}: {t}" for key, t in inputs)
            yield f"fn {name}(&mut self{args}) -> {result};"
    if target == "rust" and file["announced"] is not None:
        notices = native({"list": file["announced"]}, target, shadow=file["types"])
        yield f"fn announced(&mut self) -> {notices};"


if __name__ == "__main__":
    print(*methods(json.load(sys.stdin), sys.argv[1]), sep="\n")
