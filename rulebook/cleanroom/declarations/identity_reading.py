"""First reading of the 311-entry edition, before inspecting identity codecs."""


def issue_matches(returned, announced, run):
    holder = "Ada-" + run if run else "Ada"
    return (isinstance(returned, dict) and isinstance(returned.get("serial"), str)
            and returned == {"serial": returned["serial"], "holder": holder, "note": "Ada"}
            and (announced is None or announced == [returned["serial"]]))


# The only published constraints on model identities were Nat and String.
def model_handle(value):
    return type(value) is int and value >= 0


def model_own(value):
    return isinstance(value, str)
