"""Predictions from the 281-entry edition. Within-stage ties were unspecified."""

stages = [
    ("title", "orphan"),
    ("implicit", "missing"),
    ("key",),
    ("blank", "code", "display", "slow", "view"),
    ("longest", "laws", "shortest"),
]


def first(errors):
    for stage in stages:
        # Tentative tie break: first affected declaration or field in source.
        for error in errors:
            if error in stage:
                return error


def revised(errors):
    """Within a single observer, names precede the flag, then the view."""
    issue = first(errors)
    if issue in {"code", "display", "slow", "view"}:
        return next(key for key in ("code", "display", "slow", "view") if key in errors)
    return issue
