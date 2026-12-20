"""First predictions from the 366-entry edition's rollback, success and blockInputs."""

helper = "def double (amount : Nat) := amount + amount"


def examples(source):
    yield "outside", source, True
    anchors = ["whenever", "action fill", "let litres", "tank.water :=", "action readLevel", "end rules"]
    # Treat a rules block as a single command with a closed vocabulary.
    # Expect an error on the inserted keyword, not on the enclosing action.
    for label, command in [("def", helper), ("open", "open Nat"), ("check", "#check Nat"),
                           ("abbrev", "abbrev Litres := Nat"), ("example", "example : True := trivial")]:
        for token in anchors:
            s = source.replace(helper, "") if label == "def" else source
            indent = "    " if token in ("let litres", "tank.water :=") else "  "
            before = "" if token == "end rules" else indent
            yield (label, token), s.replace(before + token, indent + command + "\n" + before + token), False
    yield "local", source.replace(helper, "").replace("double amount", "let n := amount; n + n"), True
    yield "where", source.replace(helper, "").replace("double amount", "(fun a => a + a) amount"), True
    yield "late clause", source.replace("  action readLevel", "  whenever True, announce .rose\n  action readLevel"), False
    yield "second block", source.replace("  action readLevel",
        "end rules\nrules for tank : Model, handing back Reply, announcing Notice\n  action readLevel"), False
