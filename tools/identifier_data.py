"""Regenerate the driver identifier tables with Python's Unicode 15.1 database."""
from pathlib import Path
import unicodedata as u

if u.unidata_version != "15.1.0":
    raise SystemExit("Use Python 3.13 (Unicode 15.1.0)")


def kind(c):
    if c == "_":
        return "_"
    category = u.category(c)
    if (category.startswith("L") or category == "Nl") and c.isidentifier():
        return "U" if c.isupper() else "L" if c.islower() else "A"
    if category in ("Nd", "Mn", "Mc") and ("a" + c).isidentifier():
        return "D" if category == "Nd" else "M"


def mapping(c, result):
    # A single scalar is stored as a displacement, so adjacent rows can merge.
    if len(result) == 1:
        return str(ord(result) - ord(c))
    return ",".join(str(ord(x)) for x in result)


rows = []
starters, followers = set(), set()
for i in range(0x110000):
    c = chr(i)
    k = kind(c)
    if not k or not u.is_normalized("NFC", c):
        # A Lean request can start with a scalar that no driver accepts.
        # Step naming still lowercases it before the native validity check.
        if c.lower() != c:
            rows.append([i, i, ("X", 0, "0", mapping(c, c.lower()))])
        continue
    data = k, u.combining(c), mapping(c, c.upper()), mapping(c, c.lower())
    if rows and rows[-1][1] == i - 1 and rows[-1][2] == data:
        rows[-1][1] = i
    else:
        rows.append([i, i, data])
    # A normalized prefix can change when a following mark interacts with
    # its starter, including a starter that already contains an accent.
    if u.combining(c):
        followers.add(c)
    if not 0xAC00 <= i <= 0xD7A3:
        parts = u.normalize("NFD", c)
        if parts != c:
            starters.update([c, parts[0]])
            followers.update(parts[1:])

directory = Path(__file__).resolve().parents[1] / "unicode"
directory.mkdir(exist_ok=True)
with (directory / "identifiers.txt").open("w", encoding="ascii", newline="\n") as out:
    for start, end, data in rows:
        print(start, end, *data, file=out)

# Hangul composition is algorithmic; list all other disallowed unblocked pairs.
with (directory / "compositions.txt").open("w", encoding="ascii", newline="\n") as out:
    for c in sorted(starters):
        bad = [ord(m) for m in sorted(followers) if not u.is_normalized("NFC", c + m)]
        if bad:
            print(ord(c), *bad, file=out)
