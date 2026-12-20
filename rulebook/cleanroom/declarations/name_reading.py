"""First reading of Authoring.selection and Validation.Snapshots in the 325-entry edition."""

# Assume the global lookup described for domain selections also applies to requirements.
# Prefer the nearest enclosing namespace over opened namespaces.
predictions = {
    "one open": "Forest", "two opens": "ambiguous", "reversed": "ambiguous",
    "qualified": "Orchard", "absolute": "Forest", "repeat open": "Forest",
    "local binder": "Forest", "local only": "unknown", "open alias": "Forest",
    "hidden": "Orchard", "export": "Forest", "export twice": "Forest",
    "duplicate alias": "duplicate", "duplicate qualified": "duplicate",
    "other role": "ambiguous", "untagged": "ambiguous", "different type": "ambiguous",
    "current": "Forest", "parent": "Forest", "current untagged": "role",
    "unknown first": "unknown", "ambiguous first": "ambiguous",
    "duplicate first": "duplicate", "role first": "role", "no decision first": "decision",
}
