"""First reading of unicodeName, escaping and availableMethods (378 entries).

No length test on the source or converted name. Expect generation and
compilation to succeed for each otherwise legal spelling in either target.
"""


def spellings():
    for size in (511, 512, 1022, 1023, 1024, 1025, 2048):
        yield f"ascii-{size}", "a" * size
    for size in (340, 341, 342):
        yield f"port-{size}", "港" * size
    yield "contract", "a" + "_" * 1100 + "b"
    yield "expand", "aB" * 400
