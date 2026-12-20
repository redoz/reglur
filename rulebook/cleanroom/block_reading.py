"""First reading of the published Press and Pantry requirements."""


def inputs(groups, model):
    if model == "before":
        raise ValueError(model)
    flat = []
    for names, ty in groups:
        for name in names:
            if name in (model, "before") or any(key == name for key, _ in flat):
                raise ValueError(name)
            flat.append((name, ty))
    return flat


def pack(packed, attempts, small, large, label, *, nested=False, keep=False, extra=False):
    if label is None or (nested and label[1] != 2):
        if keep:
            return [packed, None, [["inspected", attempts + 1]], packed, attempts + 1]
        return [None, attempts + 1, [], packed, attempts]
    rows, columns = label
    count = small + large + rows * columns
    notices = [["inspected", attempts + 1]]
    if count >= 2:
        notices.append(["added", count])
        if extra and packed == 0:
            notices.append(["added", 0])
    return [packed + count, None, notices, packed + count, attempts + 1]


first_reading = {
    "grouped": True, "separate": True, "nested": True, "pair": True,
    "fallback reply": False, "fallback steps": False, "bare match": False,
    "wrong receiver": False, "model input": False, "entry input": False,
    "model local": False, "entry local": False, "duplicate": False,
    "input shadows constant": True, "local shadows constant": True,
}
