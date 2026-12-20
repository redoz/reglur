"""First reading of visible, ownership, predicateShape and publishedProof."""


def resolve(paths, modules, root, selected=()):
    seen = {}
    for module in dict.fromkeys(m for path in paths for m in path):
        for kind, name in modules[module]:
            if kind in {"scenario", "illustration", "observer"}:
                if name not in selected:
                    continue
            elif not name.startswith(root + "."):
                continue
            role = "requirement" if kind in {"rule", "transition", "invariant"} else kind
            if (role, name) in seen:
                raise ValueError(role, name)
            seen[role, name] = module
    return seen


def owner(name, chapters):
    return max((c for c in chapters if name.startswith(c + ".")), key=len, default=None)


first_reading = {
    "owner": "Toll.Charges", "proof": ["Toll.Charges.paid", "Toll.Charges.charged"],
    "diamond": True, "separate": True, "identical": False, "different": False,
    "cross role": False, "proof conflict": False, "illustration conflict": False,
    "unrelated book": True,
}
