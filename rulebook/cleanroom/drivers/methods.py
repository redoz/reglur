"""Generate driver method declarations from vocabulary JSON alone."""
import json
import re
import sys


def spelling(name, target):
    words = re.sub(r"([a-z0-9])([A-Z])", r"\1_\2", name)
    words = re.sub(r"([A-Z])([A-Z][a-z])", r"\1_\2", words).split("_")
    if target == "rust":
        return "_".join(word.lower() for word in words)
    return "".join(word[:1].upper() + word[1:] for word in words)


def native(t, target, *, box=()):
    cs = target == "csharp"
    if isinstance(t, str):
        return {"nat": "int" if cs else "u32", "int": "int" if cs else "i32",
                "bool": "bool", "string": "string" if cs else "String"}[t]
    [(kind, value)] = t.items()
    if kind == "ref":
        return f"Box<{value}>" if value in box else value
    if kind == "handle":
        return native("string", target)
    if kind == "option" and isinstance(value, dict) and "option" in value:
        raise ValueError("adjacent options cannot distinguish absent values")
    inner = native(value, target, box=box if kind == "option" else ())
    if kind == "list":
        return f"IReadOnlyList<{inner}>" if cs else f"Vec<{inner}>"
    if kind == "option":
        return f"{inner}?" if cs else f"Option<{inner}>"
    raise ValueError(t)


def methods(file, target):
    for entry in file["actions"] + file["observers"]:
        name = spelling(entry["name"], target)
        result = native(entry.get("view", file["returned"]), target)
        inputs = [(field["name"], native(field["type"], target))
                  for field in entry.get("inputs", [])]
        if target == "csharp":
            args = ", ".join(f"{t} {key}" for key, t in inputs)
            yield f"protected abstract {result} {name}({args});"
        else:
            args = "".join(f", {spelling(key, target)}: {t}" for key, t in inputs)
            yield f"fn {name}(&mut self{args}) -> {result};"
    if target == "rust" and file["announced"] is not None:
        yield f'fn announced(&mut self) -> Vec<{native(file["announced"], target)}>;'


if __name__ == "__main__":
    print(*methods(json.load(sys.stdin), sys.argv[1]), sep="\n")
