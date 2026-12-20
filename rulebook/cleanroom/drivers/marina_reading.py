"""First reading of Identity, start and driver naming in the 375-entry edition."""

# Bindings belong to the runner. Predict that a driver gets an opaque string
# and does its own lookup. No extra generated types or reserved helper names.
predictions = {
    "issue": ("intended owner text with run suffix", "string", "String"),
    "locate": ("exact allocated text", "string", "String"),
    "lookup": ("driver method", "Lookup", "lookup"),
    "handles": ("driver method", "Handles", "handles"),
    "bind": ("driver method", "Bind", "bind"),
}
