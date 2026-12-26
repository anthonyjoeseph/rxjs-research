#!/usr/bin/env python3
"""check-safe: every proof module declares `--safe`.

  check-safe.py [--src agda-impl]

Agda refuses a `--safe` module that postulates, carries an unsafe pragma, or
imports a module that is not `--safe`, so the declaration is a claim about the
module's whole cone.  What is left to a textual check is that nobody drops it.
docs/unsafe-check.md.

UNDECLARED  a module without `--safe` that does no IO, its own or imported
CLAIM       Main imports a module without `--safe` other than a test
PRAGMA      an unsafe pragma or option, where Agda does not look for one
"""
import argparse
import pathlib
import re
import sys

IMPORT = re.compile(r"^\s*(?:open\s+)?import\s+(\S+)", re.M)
OPTIONS = re.compile(r"\{-#\s*OPTIONS(.*?)#-\}", re.S)
UNSAFE = re.compile(
    r"\{-#\s*(?:(?:TERMINATING|NON_TERMINATING|NO_POSITIVITY_CHECK|NO_UNIVERSE_CHECK|REWRITE)\b"
    r"|OPTIONS[^#]*(?:--type-in-type|--no-termination-check|--no-positivity-check|--rewriting))")
IO = re.compile(r"(?:Agda\.Builtin\.)?IO(?:\.|$)")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--src", default="agda-impl")
    src = pathlib.Path(ap.parse_args().src)
    text = {".".join(p.relative_to(src).with_suffix("").parts): p.read_text()
            for p in src.rglob("*.agda")
            if not {"_build", "_cli"} & set(p.relative_to(src).parts)}
    if not text:
        print(f"unsafe-check: no modules under {src}")
        return 1
    imports = {m: set(IMPORT.findall(t)) for m, t in text.items()}
    safe = {m for m, t in text.items()
            if any("--safe" in o.split() for o in OPTIONS.findall(t))}

    # The modules that do IO: they import it, or a module that does.
    does_io = {m for m, i in imports.items() if any(IO.match(x) for x in i)}
    while True:
        more = {m for m, i in imports.items() if m not in does_io and i & does_io}
        if not more:
            break
        does_io |= more

    found = [f"UNDECLARED  {m}: no `--safe`, and it does no IO" for m in sorted(text.keys() - safe - does_io)]
    found += [f"CLAIM       Main imports {m}, which is not `--safe`"
              for m in sorted(imports.get("Main", set()) & text.keys() - safe)
              if not m.startswith("quickcheck.")]
    found += [f"PRAGMA      {m}: {u.group(0)}" for m, t in sorted(text.items()) for u in UNSAFE.finditer(t)]
    for f in found:
        print(f)
    if found:
        print("unsafe-check: RED — read docs/unsafe-check.md")
        return 1
    print(f"unsafe-check: GREEN ({len(safe)} modules --safe, {len(text) - len(safe)} doing IO)")
    return 0


sys.exit(main())
