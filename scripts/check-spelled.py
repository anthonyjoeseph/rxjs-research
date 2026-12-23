#!/usr/bin/env python3
"""spelled-check: a program an evaluator can run inside a type.
See docs/spelled-check.md.

  check-spelled.py [--src D] [--ratchet F] [--tighten]
      OPAQUE    each guarded evaluator is declared in an `opaque` block.
      UNFOLDS   no module unfolds one in more blocks than the ratchet records.
      SPELLED   no module spells more concrete programs under a transparent
                evaluator than the ratchet records for it.
  --tighten   rewrite the ratchet to the counts found, never upwards.
"""
import argparse
import os
import re
import sys

# Each guarded evaluator, and the module declaring it.
GUARDED = {'listC': 'simultaneous.Listing', 'capprox': 'denotation.Laws.Cut'}
SPELLED = 'spelled'
TRANSPARENT = ['⟦', 'approx', 'ev']
# Where every evaluator stops: a `defer` is a limit, or waits on its depth.
STUCK = {'defer'}

FORMER = re.compile(r'^    (\w+)\s*:.*→ Obs C|^    (\w+)\s*: .*Obs C Γ A$')
TOKEN = re.compile(r'[(){}⟦⟧;]|[^\s(){}⟦⟧;]+')
STOP = {'=', '→', '≡', '×', ',', ';', '⊎', '⇔', 'λ', '∀', ':', 'in', 'with'}


def formers(src):
    out = set()
    for line in open(os.path.join(src, 'Tree.agda'), encoding='utf-8'):
        if line.startswith('  record'):
            break
        m = FORMER.match(line)
        if m:
            out.add(m.group(1) or m.group(2))
    return out - STUCK


def code(path):
    """The source without comments, line structure kept."""
    s = open(path, encoding='utf-8').read()
    s = re.sub(r'\{-.*?-\}', lambda m: '\n' * m.group(0).count('\n'), s, flags=re.S)
    return re.sub(r'(?<![^\s(){};])--+(?=\s|$)[^\n]*', '', s)


def modules(src):
    for root, dirs, files in os.walk(src):
        dirs[:] = [d for d in dirs if not d.startswith('_')]
        for f in sorted(files):
            if f.endswith('.agda'):
                p = os.path.join(root, f)
                yield os.path.relpath(p, src)[:-5].replace(os.sep, '.'), p


def spelled(text, fs):
    """Evaluators applied to a program spelled by its former."""
    ts, n = TOKEN.findall(text), 0
    for i, t in enumerate(ts):
        if t not in TRANSPARENT:
            continue
        # `ev` cases on its mode, so under a variable one it is stuck.
        if t == 'ev' and ts[i + 1:i + 2] != ['nothing'] and ts[i + 1:i + 3] != ['(', 'just']:
            continue
        depth = 0
        for j in range(i + 1, min(i + 400, len(ts))):
            u = ts[j]
            if u == '⟧' and depth == 0 or depth == 0 and (u in STOP or u in ')}'):
                break
            if t == '⟦' and depth == 0 and j == i + 1 and u in fs:
                n += 1
                break
            if u in '({':
                if u == '(' and depth == 0 and ts[j + 1] in fs:
                    n += 1
                    break
                depth += 1
            elif u in ')}':
                depth -= 1
    return n


def opaque_decls(text):
    """Names given a type inside an `opaque` block, and the blocks unfolding each name."""
    decls, unfolds, ind = set(), {}, None
    lines = text.split('\n')
    for i, line in enumerate(lines):
        if not line.strip():
            continue
        k = len(line) - len(line.lstrip())
        if ind is not None and k <= ind:
            ind = None
        if re.match(r'\s*opaque\b', line):
            ind = k
        if ind is not None:
            m = re.match(r'\s*([^\s(){}]+)\s*:', line)
            if m:
                decls.add(m.group(1))
    for m in re.finditer(r'\bunfolding\b((?:[ \t]+[^\s(){}:=]+|\n[ \t]+[^\s(){}:=]+(?=[ \t]*$))+)', text, re.M):
        for name in set(m.group(1).split()):
            unfolds[name] = unfolds.get(name, 0) + 1
    return decls, unfolds


def read_ratchet(path):
    out = {}
    if os.path.exists(path):
        for line in open(path, encoding='utf-8'):
            f = line.split()
            if len(f) == 3 and not line.startswith('#'):
                out[f[0], f[1]] = int(f[2])
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--src', default='agda-impl')
    ap.add_argument('--ratchet', default='scripts/spelled-ratchet.txt')
    ap.add_argument('--tighten', action='store_true')
    a = ap.parse_args()
    fs, bad, counts = formers(a.src), 0, {}
    if not fs:
        print('spelled-check: RED — no formers read off Tree.agda')
        sys.exit(1)
    for mod, path in modules(a.src):
        text = code(path)
        decls, unfolds = opaque_decls(text)
        for name, home in GUARDED.items():
            if mod == home and name not in decls:
                print(f'spelled-check: TRANSPARENT {name}: {path} must declare it opaque')
                bad = 1
            if name in unfolds and mod != home:
                counts[mod, name] = unfolds[name]
        n = spelled(text, fs)
        if n:
            counts[mod, SPELLED] = n
    old = read_ratchet(a.ratchet)
    if a.tighten:
        new = {m: (min(n, old[m]) if m in old else n) for m, n in counts.items()} if not old \
            else {m: min(n, old[m]) for m, n in counts.items() if m in old}
        with open(a.ratchet, 'w', encoding='utf-8') as fh:
            fh.write('# Blocks unfolding each guarded evaluator, and programs spelled under a\n# transparent one, by module: docs/spelled-check.md.\n')
            for m, k in sorted(new):
                fh.write(f'{m} {k} {new[m, k]}\n')
        old = new
    for (m, k), n in sorted(counts.items()):
        if n > old.get((m, k), 0):
            what = f'SPELLED {m}: {n} programs under a transparent evaluator' if k == SPELLED else f'UNFOLDS {k}: {m} in {n} blocks'
            print(f'spelled-check: {what}, {old.get((m, k), 0)} allowed')
            bad = 1
    if bad:
        print('spelled-check: RED — read docs/spelled-check.md')
        sys.exit(1)
    slack = sum(old.values()) - sum(counts.values())
    sp = sum(n for (_, k), n in counts.items() if k == SPELLED)
    print(f'spelled-check: GREEN ({sp} spelled programs, {sum(counts.values()) - sp} unfolding blocks'
          + (f'; {slack} under the ratchet — make spelled-tighten)' if slack else ')'))


if __name__ == '__main__':
    main()
