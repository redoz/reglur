"""C# source generation from effective analyzer settings and additional texts."""
import codecgen
from declarations import declarations
from hosts import generate
from integration import namespace
from macro_input import vocabulary
from methods import csharp_method_names


def emit(root, files):
    books = [(path, text) for path, text in files if path.lower().endswith(".rulebook.json")]
    if not books:
        return None, []
    path, text = books[0]
    try:
        ns = namespace(root, [path for path, _ in books])
        if text is None:
            raise ValueError("could not read text")
        file = vocabulary(text, csharp=True)
        csharp_method_names(file)
        # Check authored types before action parameters and private dispatch types.
        list(declarations(file, "csharp"))
        data, driver, _, outputs = generate(file, csharp_only=True)
        source = "\n".join([*codecgen.csharp(data, outputs, ns), *driver])
        return source, []
    except ValueError as error:
        name = path.replace("\\", "/").split("/")[-1]
        return None, [dict(Id="REGLUR001", severity="Error", location="None",
                           message=f"{name}: {error}")]
