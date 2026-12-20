"""First reading: substitute the recursive type before inspecting container fields."""
from generic import specialize


def record(visit, **fields):
    return {"record": [{"name": k, "type": visit(t)} for k, t in fields.items()]}


def choice(visit, **cases):
    return {"choice": [{"name": k, "fields": record(visit, **fields)["record"]}
                       for k, fields in cases.items()]}


def folders():
    entry = ("Entry",)
    return specialize({
        "Entry": lambda visit: choice(visit, folder={"items": ("Contents", entry)},
                                      link={"destination": ("Shortcut", entry)}),
        "Contents": lambda visit, a: record(visit, children=("List", a)),
        "Shortcut": lambda visit, a: record(visit, target=("Option", a)),
    }, entry)


def redirects():
    page = ("Page",)
    return specialize({
        "Page": lambda visit: choice(visit, redirect={"destination": ("Destination", page)}),
        "Destination": lambda visit, a: record(visit, target=a),
    }, page)


def folder(*children):
    return {"folder": {"items": {"children": list(children)}}}


def link(target=None):
    return {"link": {"destination": {"target": target}}}


samples = [folder(), link(), folder(link(folder()), link())]
