"""First reading of the 320-entry edition, before comparing selection elaborators."""

def predict(mode, view, items):
    if mode == "laws" and view == "g":
        return "observer"
    if view in ("z", "scalar"):
        return "domain"
    for item in items:
        if item == "missing":
            return "unknown"
        if item in ("Bed", "Garden", "Phase", "Nat", "planted"):
            return "role"
        if item == "watering" and mode == "valid" or item in ("near", "located") and mode == "step":
            return "role"
        if view in ("m", "mapView"):
            return "collection"
    return "ok"
