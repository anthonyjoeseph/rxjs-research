#!/usr/bin/env python3
"""The lines one module brings in: `make lines M=<module>`.

Every module Main reaches only THROUGH the named one, with its line count
and the total: what would go if that module did.  A module something else
also uses is not charged to it.  docs/lines.md.
"""
import pathlib
import re
import sys

IMPORT = re.compile(r"^\s*(?:open\s+)?import\s+(\S+)", re.M)


def reached(imports, root, without=None):
    seen, todo = set(), [root]
    while todo:
        m = todo.pop()
        if m in seen or m == without or m not in imports:
            continue
        seen.add(m)
        todo += imports[m]
    return seen


def main():
    if len(sys.argv) != 2:
        sys.exit("usage: make lines M=<module, dotted>")
    name = sys.argv[1]
    src = pathlib.Path(__file__).resolve().parent.parent / "agda-impl"
    text = {".".join(p.relative_to(src).with_suffix("").parts): p.read_text()
            for p in src.rglob("*.agda")
            if not {"_build", "_cli"} & set(p.relative_to(src).parts)}
    if name not in text:
        sys.exit(f"lines: no module {name}")
    imports = {m: set(IMPORT.findall(t)) for m, t in text.items()}
    only = reached(imports, "Main") - reached(imports, "Main", without=name)
    if not only:
        sys.exit(f"lines: Main does not reach {name}")
    count = {m: text[m].count("\n") for m in only}
    for m in sorted(only, key=lambda m: (-count[m], m)):
        print(f"{count[m]:6}  {m}")
    print(f"{sum(count.values()):6}  lines in {len(only)} module(s) only {name} brings in")


main()
