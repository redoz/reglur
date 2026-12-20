"""First reading: recursive references close a graph; values still need a last leg."""
from generic import specialize


def routes(item):
    def case(name, **fields):
        return {"name": name, "fields": [{"name": k, "type": t} for k, t in fields.items()]}

    def route(visit, a):
        return {"choice": [case("finish"), case("travel", leg=visit(("Leg", a))),
                           case("pause", rest=visit(("Route", a)))]}

    def leg(visit, a):
        return {"choice": [case("via", port=visit(a), next=visit(("Route", a)))]}

    return specialize({"Route": route, "Leg": leg}, ("Route", item))


def itinerary(*stops):
    route = "finish"
    for stop in reversed(stops):
        route = ({"pause": {"rest": route}} if stop is None else
                 {"travel": {"leg": {"via": {"port": stop, "next": route}}}})
    return route


samples = [itinerary(), itinerary(None), itinerary("Dover", None, "Calais")]
