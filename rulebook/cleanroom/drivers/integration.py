"""Project and module decisions from the published driver requirements."""
from methods import CSHARP_KEYWORDS, type_name, validate


def initial_namespace(root):
    return root + ".Rulebook" if root else "Rulebook"


def initial_exports(file):
    return {*file["types"], "Driver", "serve", "Run"}


def namespace(root, files):
    books = [name for name in files if name.lower().endswith(".rulebook.json")]
    if not books:
        return None
    if len(books) != 1:
        raise ValueError("one vocabulary per compilation")
    if root:
        for part in root.split("."):
            validate(part.removeprefix("@"), "csharp")
            if part in CSHARP_KEYWORDS:
                raise ValueError("reserved namespace component")
    return initial_namespace(root)


def exports(file):
    types = {type_name(name, "rust") for name in file["types"]}
    return types | {"Driver", "serve", "session", "FINGERPRINT"}
