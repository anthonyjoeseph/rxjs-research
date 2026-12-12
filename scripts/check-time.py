#!/usr/bin/env python3
"""time-check: what only the clock reports.  See docs/time-check.md.

  check-time.py profile --log L [--budget-ms N] [--exempt F] [--base REF]
      Every definition in L's `--profile=definitions` tables within the
      budget, unless F names it; and F no longer than at REF.
  check-time.py lets [--src D]
      No pattern `let` in a module the compiled binaries import.
"""
import argparse
import os
import re
import subprocess
import sys

ROW = re.compile(r'^(\S+)\s+([\d,]+)ms\s*$')
NOT_DEFS = {'Total', 'Miscellaneous'}
RUNTIME_ROOTS = ['quickcheck/Bug-Cache-Runner.agda', 'quickcheck/Oracle-CLI.agda']
IMPORT = re.compile(r'^\s*(?:open\s+)?import\s+([^\s(;]+)', re.M)
PATTERN_LET = re.compile(r'\blet\s*\(')


def read_names(text):
    names = []
    for line in text.splitlines():
        line = line.split('#', 1)[0].strip()
        if line:
            names.append(line)
    return names


def times(log):
    """Max over every table in the log: a staged build prints one per process."""
    out = {}
    with open(log, encoding='utf-8', errors='replace') as fh:
        for line in fh:
            m = ROW.match(line.rstrip('\n'))
            if not m or m.group(1) in NOT_DEFS:
                continue
            ms = int(m.group(2).replace(',', ''))
            out[m.group(1)] = max(ms, out.get(m.group(1), 0))
    return out


def profile(a):
    if not os.path.exists(a.log):
        print(f'time-check: RED — no profile log at {a.log}')
        return 1
    ts = times(a.log)
    exempt = set(read_names(open(a.exempt).read())) if os.path.exists(a.exempt) else set()
    bad = 0

    over = sorted(((ms, n) for n, ms in ts.items() if ms > a.budget_ms and n not in exempt), reverse=True)
    for ms, n in over:
        print(f'time-check: OVER BUDGET {ms / 1000:.1f}s > {a.budget_ms / 1000:.0f}s  {n}')
    bad |= bool(over)

    base = None
    if a.base_list:
        base = open(a.base_list).read()
    elif a.base:
        r = subprocess.run(['git', 'show', f'{a.base}:{a.exempt}'], capture_output=True, text=True)
        base = r.stdout if r.returncode == 0 else None
    if base is not None:
        added = sorted(exempt - set(read_names(base)))
        for n in added:
            print(f'time-check: NEW EXEMPTION {n}  (the list only shrinks: lift the definition instead)')
        bad |= bool(added)

    for n in sorted(n for n in exempt if n in ts and ts[n] <= a.budget_ms):
        print(f'time-check: now {ts[n] / 1000:.1f}s, delete its exemption: {n}')

    checked = len(ts)
    if bad:
        print('time-check: RED — read docs/agda-traps.md, "Cost"')
        return 1
    print(f'time-check: GREEN ({checked} definitions timed, budget {a.budget_ms / 1000:.0f}s, {len(exempt)} exempt)')
    return 0


def closure(src):
    seen, stack = set(), [r[:-len('.agda')].replace('/', '.') for r in RUNTIME_ROOTS]
    while stack:
        m = stack.pop()
        p = os.path.join(src, m.replace('.', '/') + '.agda')
        if m in seen or not os.path.exists(p):
            continue
        seen.add(m)
        stack.extend(IMPORT.findall(open(p, encoding='utf-8').read()))
    return sorted(seen)


def lets(a):
    bad = 0
    mods = closure(a.src)
    for m in mods:
        p = os.path.join(a.src, m.replace('.', '/') + '.agda')
        for i, line in enumerate(open(p, encoding='utf-8'), 1):
            code = line.split('--', 1)[0]
            if PATTERN_LET.search(code):
                print(f'time-check: PATTERN LET in runtime module {p}:{i}: {line.strip()}')
                bad = 1
    if bad:
        print('time-check: RED — read docs/agda-traps.md, "Runtime"')
        return 1
    print(f'time-check lets: GREEN ({len(mods)} runtime modules)')
    return 0


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest='cmd', required=True)
    p = sub.add_parser('profile')
    p.add_argument('--log', required=True)
    p.add_argument('--budget-ms', type=int, default=10000)
    p.add_argument('--exempt', default='agda-impl/slow-definitions.txt')
    p.add_argument('--base')
    p.add_argument('--base-list', help='the base list as a file, for the selftest')
    l = sub.add_parser('lets')
    l.add_argument('--src', default='agda-impl')
    a = ap.parse_args()
    sys.exit(profile(a) if a.cmd == 'profile' else lets(a))


if __name__ == '__main__':
    main()
