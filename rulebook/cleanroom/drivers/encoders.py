"""First reading: use an available encoder, derive only missing layers.

The vocabulary comes from declarations. A driver reads the declared keys
and cannot detect substitution of another valid value.
"""


def shipment(labels, encode):
    return {"labels": [encode(zone, priority) for zone, priority in labels]}


def label(zone, priority):
    return {"zone": zone, "priority": priority}


labels = [("east", None), ("west", 0)]
cases = {
    "derived": label,
    "explicit": label,
    "extra": lambda z, p: {**label(z, p), "printed": True},
    "substituted": lambda z, p: label("north", p),
    "missing": lambda z, p: {"zone": z} if p is None else label(z, p),
    "renamed": lambda z, p: {"area": z, "priority": p},
    "wrong type": lambda z, p: label(z, "high"),
    "scalar": lambda z, p: z,
}


def receive(value):
    decoded = []
    for item in value["labels"]:
        if not isinstance(item, dict) or not isinstance(item.get("zone"), str) or "priority" not in item:
            return None
        p = item["priority"]
        if p is not None and (type(p) is not int or p < 0):
            return None
        decoded.append(label(item["zone"], p))
    return {"labels": decoded}
