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
      contents:all('nav a').map(a=>a.hash),links};
    }"""
    with sync_playwright() as pw:
        chromium = pw.chromium.launch(executable_path=browser)
        page = chromium.new_page()
        errors = []
        page.on("pageerror", lambda e: errors.append(str(e)))
        page.goto((build / f"{name}-{module}.html").as_uri())
        result = {"#whole": page.evaluate(probe)}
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
    for module in ("Second", "Publication"):
        invoke(build, [module + ".lean", "-o", build / (module + ".olean")])
    failed = False
    for name in ("Dispatch", "Garden", "Signal"):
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
                  "chapters,", len(actual["examples"]), "examples match")
    sys.exit(int(failed))
