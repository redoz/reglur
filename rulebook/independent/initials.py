"""Build the independent Lean reader's lowercase pairs from Python 3.13."""
from pathlib import Path
import unicodedata

if unicodedata.unidata_version != "15.1.0":
    raise SystemExit("Use Python 3.13 (Unicode 15.1.0)")

with Path(__file__).with_suffix(".txt").open("w", encoding="utf8", newline="\n") as output:
    for c in map(chr, range(128, 0x110000)):
        if c.lower() != c:
            print(c + c.lower(), file=output)
