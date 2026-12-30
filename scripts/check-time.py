#!/usr/bin/env python3
"""time-check: what only the clock reports.  See docs/time-check.md.

  check-time.py profile --log L [--budget-ms N]
      Every definition in L's `--profile=definitions` tables within the
      budget.
  check-time.py lets [--src D]
      No pattern `let` in a module the compiled binaries import.
  check-time.py conv --log L [--base B] [--top N]
      A report, never a verdict: the comparisons each module settled by
      unfolding, from L's `--profile=conversion` tables; against B's with
      --base, for the modules both logs checked.
"""
import argparse
import os
import re
import sys

ROW = re.compile(r'^(\S+)\s+([\d,]+)ms\s*$')
STATS = re.compile(r'^Statistics for (\S+)')
REDUCED = re.compile(r'^compare by reduction\s+([\d,]+)\s*$')
NOT_DEFS = {'Total', 'Miscellaneous'}
RUNTIME_ROOTS = ['quickcheck/Bug-Cache-Runner.agda', 'quickcheck/Laws-Runner.agda', 'quickcheck/Oracle-CLI.agda']
IMPORT = re.compile(r'^\s*(?:open\s+)?import\s+([^\s(;]+)', re.M)
PATTERN_LET = re.compile(r'\blet\s*\(')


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
    over = sorted(((ms, n) for n, ms in ts.items() if ms > a.budget_ms), reverse=True)
    for ms, n in over:
        print(f'time-check: OVER BUDGET {ms / 1000:.1f}s > {a.budget_ms / 1000:.0f}s  {n}')
    if over:
        print('time-check: RED — read docs/agda-traps.md, "Cost"')
        return 1
    print(f'time-check: GREEN ({len(ts)} definitions timed, budget {a.budget_ms / 1000:.0f}s)')
    return 0


def conversions(log):
    """Module -> comparisons settled by unfolding, the accumulated table left out."""
    out, mod = {}, None
    with open(log, encoding='utf-8', errors='replace') as fh:
        for line in fh:
            m = STATS.match(line)
            if m:
                mod = m.group(1)
                out.setdefault(mod, 0)
            elif line.startswith('Accumulated'):
                mod = None
            elif mod:
                m = REDUCED.match(line)
                if m:
                    out[mod] = max(out[mod], int(m.group(1).replace(',', '')))
    return out


def conv(a):
    if not os.path.exists(a.log):
        print(f'conv-report: no profile log at {a.log}')
        return 1
    new = conversions(a.log)
    if a.base:
        old = conversions(a.base)
        both = [m for m in new if m in old]
        for m in sorted(both, key=lambda m: -abs(new[m] - old[m]))[:a.top]:
            print(f'  {old[m]:>10,} -> {new[m]:>10,}  {m}')
        print(f'conv-report: {sum(old[m] for m in both):,} -> {sum(new[m] for m in both):,}'
              f' comparisons by unfolding, over the {len(both)} modules in both logs')
        return 0
    for m in sorted(new, key=lambda m: -new[m])[:a.top]:
        print(f'  {new[m]:>10,}  {m}')
    print(f'conv-report: {sum(new.values()):,} comparisons by unfolding in {len(new)} modules')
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
    l = sub.add_parser('lets')
    l.add_argument('--src', default='agda-impl')
    c = sub.add_parser('conv')
    c.add_argument('--log', required=True)
    c.add_argument('--base')
    c.add_argument('--top', type=int, default=10)
    a = ap.parse_args()
    sys.exit({'profile': profile, 'lets': lets, 'conv': conv}[a.cmd](a))


if __name__ == '__main__':
    main()
