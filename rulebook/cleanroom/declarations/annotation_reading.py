"""Predictions from the published selection, conclusion and illustration rules."""

arity = {"rule": 2, "invariant": 1, "transition": 2}


def declaration(kind, title, binders, result="Prop"):
    return bool(title.strip(" \t\r\n")) and len(binders) == arity[kind] and result == "Prop" and all(
        explicit and fixed for _, explicit, fixed in binders
    ) and (kind != "transition" or binders[0][0] == binders[1][0])


def conclusion(node):
    head, *children = node
    if head in ("forall", "let"):
        return conclusion(children[-1])
    if head == "and":
        # Scale corrected the original assumption that links are deduplicated.
        return [target for child in children for target in conclusion(child)]
    return [head] if head in ("inRange", "rises", "exactWeight") else []


first_reading = {
    "grouped": True, "implicit": False, "anonymous": True, "dependent": False,
    "abbrev": True, "opaque": False, "blank": False, "two roles": False,
    "undecidable declaration": True, "undecidable selection": False,
    "no targets": False, "negation": False, "disjunction": False,
    "assumption": False, "implication": True, "alias conclusion": False,
    "duplicate illustration": False, "non theorem": False, "axiom": False,
}
