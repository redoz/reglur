"""Predictions from Authoring and Tally, with the original default assumption recorded below."""
import re


def title_valid(template, inputs):
    remaining = re.sub(r"\{([^{}]+)\}", lambda m: "" if m[1] in inputs else m[0], template)
    return "{" not in remaining and "}" not in remaining


def members(declarations):
    steps = []
    observers = []
    for kind, name, args, title in declarations:
        if kind == "observer":
            if not title.strip(" \t\r\n") or any(o["shownAs"] == title or o["name"] == name for o in observers):
                raise ValueError("observer name")
            observers.append(dict(name=name, shownAs=title, slow=args, view={"ref": "Reading"}))
            continue
        if not title_valid(title, args) or len(set(args)) != len(args):
            raise ValueError("invalid step")
        step = dict(name=name, inputs=[dict(name=k, type="nat") for k in args])
        if kind == "fixture":
            step["fixture"] = True
        steps.append(step)
    return steps, observers


bakery = [
    ("fixture", "stockShelf", ["loaves"], "stock {loaves} loaves"),
    ("request", "sell", ["boxes", "size"], "sell {boxes} boxes of {size}; record {boxes} boxes"),
    ("action", "restock", ["whole", "sliced"], "return {whole} whole and {sliced} sliced"),
    ("observer", "shelf", False, "on display"),
    ("observer", "count", True, "stock count"),
]

# The original book required named inputs but said nothing about default arguments.
first_reading = {
    "grouped": True, "implicit": False, "instance": False, "anonymous": False,
    "explicit default": True, "omit function default": False, "omit field default": False,
    "missing display": False, "empty display": False, "duplicate display": False,
    "duplicate observer": False, "orphan handler": False, "extra handler input": False,
}


def may_omit(request_field, default):
    return default and not request_field


def expected_script():
    inputs = [(12,), (3, 2), (1, 2)]
    calls = []
    titles = []
    for (kind, name, keys, template), values in zip(bakery, inputs):
        args = dict(zip(keys, values))
        calls.append([{name: args}])
        titles.append(("setup: " if kind == "fixture" else "") + template.format(**args))
    return [calls], titles
