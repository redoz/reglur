"""First reading of Composition and Writing a rulebook."""

fields = {
    "chapter": {"description"},
    "declare_actions": set(),
    "declare_rulebook": {"laws", "pickAction", "randomScenarios", "shortest", "longest"},
}


generated = {"name", "chapters", "catalog", "start", "perform", "isFixture",
             "observers", "scenarios", "vocabulary", "title"}


def collect(command, entries):
    """Assume named fields are unordered and diagnose the first invalid key."""
    values = {}
    for key, value in entries:
        if command == "declare_rulebook" and key in generated:
            raise ValueError(f"repeated:{key}")
        if key not in fields[command]:
            raise ValueError(f"unknown:{key}")
        if key in values:
            raise ValueError(f"repeated:{key}")
        values[key] = value
    return values


def select(namespace, assembled):
    if namespace in assembled:
        return namespace
    if len(assembled) == 1:
        return assembled[0]
    raise ValueError("ambiguous" if assembled else "missing")


def actions(steps, assembled):
    pending = [(model, short) for model, short in steps if model not in assembled]
    if not pending:
        raise ValueError("missing")
    names = [name for _, name in pending]
    if len(set(names)) != len(names):
        raise ValueError("steps")
    if len(set(model for model, _ in pending)) != 1:
        raise ValueError("models")
    return names
