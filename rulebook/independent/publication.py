"""Publish the same Lean source twice. Compare data, not HTML or CSS."""
import difflib
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

here = Path(__file__).resolve().parent
build = here.parent / ".lake/independent/publication"
reference = here.parents[1] / ".lake/build/lib/lean"
lean = shutil.which("lean") or str(Path.home() / ".elan/bin/lean")


def invoke(path, args, source=None):
    # Lean resolves include_str relative to the source file's parent.
    if args and str(args[0]).endswith(".lean"):
        args = [here / args[0], *args[1:]]
    p = subprocess.run([lean, *args], cwd=here, env=dict(os.environ, LEAN_PATH=str(path)),
                       input=source, capture_output=True, text=True, encoding="utf-8", timeout=120)
    if p.returncode:
        raise SystemExit(p.stdout + p.stderr)
    return p.stdout


def publish(name, source, module):
    file = build / f"{name}-{module}.html"
    if module == "Reglur":
        source += f'\n#eval {name}.rulebook.main ["report",{json.dumps(str(file))}]'
        file.unlink(missing_ok=True)
        invoke(reference, ["--stdin"], source)
    else:
        source = source.replace("import Reglur", "import Publication")
        source += f"""
namespace {name}
publish_edition
#eval do
  let data ← IO.ofExcept (rulebook.edition publication)
  IO.println data.compress
end {name}
"""
        payload = invoke(build, ["--stdin"], source).splitlines()[-1]
        html = (here / "Edition.html").read_text(encoding="utf-8")
        file.write_text(html.replace("<!--DATA-->", payload.replace("<", "\\u003c")), encoding="utf-8")
    raw = file.read_text(encoding="utf-8").split('id="book">')[1].split("</script>")[0]
    data = json.loads(raw)
    data.pop("generatorVersion", None)
    return data


def lines(data):
    return json.dumps(data, ensure_ascii=False, indent=2, sort_keys=True).splitlines()


def check_domain(source, module):
    """Compare every derived check, including the ones after the first failure."""
    call = """law.check {
          action := none, returned := .null, announced := .null,
          before := old, after := new}"""
    if module != "Reglur":
        source = source.replace("import Reglur", "import Publication")
    source += """
open Library Lean
def samples : List Catalogue :=
  let branch : Branch := ⟨1,[1],1,⟨0,none⟩⟩
  let copy : Copy := ⟨1,1,.available,0,0⟩
  [⟨[],[]⟩, ⟨[branch],[]⟩, ⟨[],[copy]⟩, ⟨[branch,branch],[copy]⟩,
   ⟨[branch],[copy,copy]⟩, ⟨[branch],[copy,{copy with number := 2},{copy with number := 2}]⟩,
   ⟨[branch],List.replicate 9 copy⟩, ⟨[branch],[copy]⟩,
   ⟨[branch],[copy,{copy with stage := .retired}]⟩,
   ⟨[branch],[{copy with stage := .retired},copy]⟩,
   ⟨[branch],[{copy with stage := .lent}]⟩, ⟨[branch],[{copy with stage := .retired}]⟩]
#eval do
  let mut results := #[]
  for a in samples do
    for b in samples do
      let old := [(catalogue.name,toJson a)]
      let new := [(catalogue.name,toJson b)]
      for law in rulebook.laws do
        let value ← IO.ofExcept (CHECK)
        results := results.push (toJson value)
  IO.println (Json.arr results).compress
""".replace("CHECK", call)
    output = invoke(reference if module == "Reglur" else build, ["--stdin"], source)
    return json.loads(output.splitlines()[-1])


def rejected(source, module):
    if module != "Reglur":
        source = source.replace("import Reglur", "import Publication")
        source += "\nnamespace Library\npublish_edition\nend Library\n"
    path = reference if module == "Reglur" else build
    result = subprocess.run([lean, "--stdin"], cwd=here, env=dict(os.environ, LEAN_PATH=str(path)),
                            input=source, capture_output=True, text=True, encoding="utf-8", timeout=90)
    return result.returncode == 1 and "error" in result.stdout


def compare_domain(source):
    left = check_domain(source, "Second")
    right = check_domain(source, "Reglur")
    if left != right or len(left) != 1008 or not all({True, False} == set(left[i::7]) for i in range(7)):
        raise ValueError("Domain checks differ or a check lacks a positive or negative control")
    print("Library: 7 derived checks matched across 144 snapshot pairs")
    variants = [
        ("entity number", "entity missingKey"),
        ("@[entity code]", "@[value, entity code]"),
        ("@[value]\nstructure Limit", "@[value]\nstructure Parametric (α : Type) where\n  entry : α\n\nstructure Limit"),
        ("copies : List Copy", "copies : List Nat"),
        ("between 0 8", "between 9 8"),
        ("per earlier", "per other"),
        ("copies : List Copy", "copies : List Copy\n  duplicates : List Copy"),
        ("(.available,.lent), ", ""),
        ("terminal := [.retired]", "terminal := [.retired,.lent]"),
    ]
    # Remove unrelated uses and compile the reduced book before changing it.
    base = (source.split('@[invariant "Identify every copy"]')[0] + "end Lending\n" +
            source[source.index("inductive Answer"):source.index("namespace Intake")] +
            source[source.index("structure Model"):source.index("@[observer]")] +
            '\ndeclare_rulebook "Library"\nend Library\n')
    for module in ("Second", "Reglur"):
        if rejected(base, module):
            raise ValueError(f"{module} rejected the valid control")
    for old, new in variants:
        if old not in base:
            raise ValueError(f"Library no longer contains {old}")
        bad = base.replace(old, new)
        for module in ("Second", "Reglur"):
            if not rejected(bad, module):
                raise ValueError(f"{module} did not reject {new!r} in place of {old!r}")
    print(f"Library: both publishers rejected {len(variants)} invalid declarations")


def compare_readings(source):
    # Change the checked propositions without changing their titles.
    changes = [
        ("b.units + r.amount = a.units", "b.units = a.units + r.amount"),
        ("b.number,b.zone,b.status", "b.zone,b.number,b.status"),
        ("length + 1", "length + 2"),
        ("r.target ≠ .removed", "r.target ≠ .removed ∧ r.number = 2"),
        ("b.number = r.number then", "b.number = r.number + 1 then"),
        ("s.amount = o.amount", "s.amount = o.reference"),
    ]
    for old, new in changes:
        if old not in source:
            raise ValueError(f"Warehouse no longer contains {old}")
        source = source.replace(old, new)
    source = source.replace("Warehouse", "Depot")
    actual = publish("Depot", source, "Second")
    expected = publish("Depot", source, "Reglur")
    if actual != expected:
        raise ValueError("\n".join(difflib.unified_diff(lines(expected), lines(actual), n=1)))
    readings = {x["name"]: x["reading"] for x in actual["catalog"] if "reading" in x}
    for name in ("append", "access", "statusOnly", "matching"):
        if readings[name] is not None:
            raise ValueError(f"Expected Lean fallback for {name}")
    if not readings["stable"] or "must increase" not in readings["units"][0]["requirements"][1]:
        raise ValueError("The reading did not follow the changed proposition")
    print("Depot: 2 changed readings and 4 Lean fallbacks matched")


def navigation(browser, name, module):
    """Follow chapter links and compare the rendered destinations in every scope."""
    from playwright.sync_api import sync_playwright
    probe = """()=>{
    const all=s=>Array.from(document.querySelectorAll(s));
    const items=all('article [id]').filter(x=>/^[RLECP]\\d+$/.test(x.id)&&!x.closest('[hidden]'));
    const links={};
    for(const item of items){
      links[item.id]=Array.from(item.querySelectorAll('a'),a=>a.hash)
        .filter(h=>/[#/][RLECP]\\d+$/.test(h)).sort();
    }
    return {sections:all('article section:not([hidden])').map(s=>s.id),
      transitions:all('#domain a').map(a=>a.hash).filter(h=>h.includes('step-')).sort(),
      contents:all('nav a').map(a=>a.hash),links};
    }"""
    with sync_playwright() as pw:
        chromium = pw.chromium.launch(executable_path=browser)
        page = chromium.new_page()
        errors = []
        page.on("pageerror", lambda e: errors.append(str(e)))
        page.goto((build / f"{name}-{module}.html").as_uri())
        result = {"#whole": page.evaluate(probe)}
        if name == "Library":
            link = page.locator('#domain a[href="#step-1-1"]').first
            link.evaluate("a=>{for(let p=a.parentElement;p;p=p.parentElement) if(p.matches('details')) p.open=true}")
            link.click(timeout=5000)
            page.wait_for_selector("#step-1-1", state="visible", timeout=5000)
        for link in page.locator("nav .chapters a").all():
            target = link.get_attribute("href")
            link.click()
            page.wait_for_selector("nav .chapters a[aria-current][href='" + target + "']")
            result[target] = page.evaluate(probe)
        chromium.close()
        if errors:
            raise ValueError(errors)
        if not result["#whole"]["sections"]:
            raise ValueError(f"{module} did not render {name}")
        return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--browser", help="Path to a Chromium browser for offline navigation checks")
    args = parser.parse_args()
    build.mkdir(parents=True, exist_ok=True)
    for module in ("Second", "Domain", "Readings", "Effects", "Publication"):
        invoke(build, [module + ".lean", "-o", build / (module + ".olean")])
    failed = False
    for name in ("Fleet", "Library", "Warehouse", "Dispatch", "Garden", "Signal"):
        source = (here.parent / f"Fixtures/{name}.lean").read_text(encoding="utf-8")
        actual = publish(name, source, "Second")
        expected = publish(name, source, "Reglur")
        if args.browser:
            actual["navigation"] = navigation(args.browser, name, "Second")
            expected["navigation"] = navigation(args.browser, name, "Reglur")
            print(name, len(actual["navigation"]), "browser scopes compared")
        if actual != expected:
            print("\n".join(difflib.unified_diff(lines(expected), lines(actual), "Reglur", "Second", n=1)))
            failed = True
        else:
            print(name, len(actual["catalog"]), "catalog entries,", len(actual["chapters"]),
                  "chapters,", len(actual["examples"]), "examples,",
                  sum(bool(x.get("reading")) for x in actual["catalog"]), "readings match")
    compare_domain((here.parent / "Fixtures/Library.lean").read_text(encoding="utf-8"))
    compare_readings((here.parent / "Fixtures/Warehouse.lean").read_text(encoding="utf-8"))
    sys.exit(int(failed))
