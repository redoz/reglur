"""First reading: specialize by argument, share repeated references, require finite values."""


def label(term):
    if isinstance(term, str):
        return term
    head, *args = term
    return head + ("Of" + "".join(map(label, args)) if args else "")


def specialize(templates, root):
    types = {}
    seen = {}

    def visit(term):
        if isinstance(term, str):
            return term.lower()
        head, *args = term
        if head in ("List", "Array", "Option"):
            return {"option" if head == "Option" else "list": visit(args[0])}
        key = label(term)
        if key in seen and seen[key] != term:
            raise ValueError("ambiguous type label")
        if key not in seen:
            seen[key] = term
            types[key] = templates[head](visit, *args)
        return {"ref": key}

    visit(root)
    return types


def require_finite(types):
    known = set()

    def possible(t):
        return not isinstance(t, dict) or "ref" not in t or t["ref"] in known

    while len(known) < len(types):
        before = len(known)
        for name, definition in types.items():
            groups = [definition["record"]] if "record" in definition else [
                case["fields"] for case in definition["choice"]]
            if any(all(possible(f["type"]) for f in group) for group in groups):
                known.add(name)
        if len(known) == before:
            missing = [k for k in types.keys() - known if types[k].get("choice") != []]
            if missing:
                raise ValueError(f"no finite value: {sorted(missing)}")
            return


def routes(a, b):
    def path(visit, item):
        return {"choice": [{"name": "stop", "fields": []}, {"name": "via", "fields": [
            {"name": "point", "type": visit(item)},
            {"name": "rest", "type": visit(("Path", item))}]}]}

    def plan(visit, first, second):
        return {"record": [{"name": field, "type": visit(("Path", item))}
                           for field, item in [("outward", first), ("home", second), ("alternative", first)]]}

    return specialize({"Plan": plan, "Path": path}, ("Plan", a, b))


def station():
    """Only a named constructor has a label. Supply the remaining argument at the field."""
    def record(visit, **fields):
        return {"record": [{"name": name, "type": visit(t)} for name, t in fields.items()]}

    def series(visit, constructor, item):
        return record(visit, readings=(*constructor, item))

    def readings(visit):
        return record(visit, history=("Series", ("List",), "Nat"),
                      latest=("Series", ("Option",), "Nat"),
                      sensor=("Series", ("Tagged", "String"), "Bool"))

    return specialize({"Station": readings, "Series": series,
                       "Tagged": lambda visit, k, v: record(visit, key=k, value=v)}, ("Station",))
