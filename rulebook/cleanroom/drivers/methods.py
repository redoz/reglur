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


def type_name(name, target):
    if target == "csharp" and name in {"record", "file", "required", "scoped"}:
        return "@" + name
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
        name = type_name(value, target)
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


def methods(file, target):
    reserved = {"limit"}
    if target == "csharp":
        reserved = OBJECT_MEMBERS | {"Driver", "Serve", "Cancellation", "Fingerprint",
                                     "AskObservers", "BindAction", "TakeAnnounced"}
    if file["announced"] is not None:
        reserved.add("Announce" if target == "csharp" else "announced")
    for entry in file["actions"] + file["observers"]:
        name = spelling(entry["name"], target)
        if name in reserved:
            raise ValueError(f"reserved or duplicate method: {name}")
        reserved.add(name)
        result = native(entry.get("view", file["returned"]), target, shadow=file["types"])
        inputs = [(identifier(field["name"], target) if target == "csharp" else spelling(field["name"], target),
                   native(field["type"], target, shadow=file["types"]))
                  for field in entry.get("inputs", [])]
        if len(set(key for key, _ in inputs)) != len(inputs):
            raise ValueError(f"duplicate parameter in {name}")
        if target == "csharp":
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
