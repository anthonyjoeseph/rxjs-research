#!/usr/bin/env python3
"""spelled-check: a program an evaluator can run inside a type.
See docs/spelled-check.md.

  check-spelled.py [--src D]
      TRANSPARENT  a guarded evaluator is declared outside an `opaque` block.
      UNFOLDS      a module other than its own unfolds one.
      SPELLED      a program spelled under a transparent evaluator, past the
                   one former an equation of that evaluator steps by.
"""
import argparse
import os
import re
import sys

# Each guarded evaluator, and the module declaring it.
GUARDED = {'listC': 'simultaneous.Listing', 'capprox': 'denotation.Laws.Cut'}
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


def program(ts, i, fs):
    """The tokens of the program the evaluator at `i` is applied to, up to its
    closing bracket, or None: the first bracketed argument naming a former."""
    if ts[i] == '⟦':
        depth = 0
        for j in range(i + 1, len(ts)):
            depth += (ts[j] == '⟦') - (ts[j] == '⟧')
            if depth < 0:
                return ts[i + 1:j]
        return None
    depth = 0
    for j in range(i + 1, len(ts)):
        u = ts[j]
        if depth == 0 and (u in STOP or u in (')', '}', '⟧')):
            return None
        if u in ('(', '{'):
            depth += 1
            start = j if depth == 1 else start
        elif u in (')', '}'):
            depth -= 1
            if depth == 0 and fs & set(ts[start:j]):
                return ts[start + 1:j]
    return None


def spelled(text, fs):
    """Programs an evaluator can run: a former anywhere but alone at the head,
    where its evaluator takes the one step an equation states and stops."""
    ts, out = TOKEN.findall(text), []
    for i, t in enumerate(ts):
        if t not in TRANSPARENT:
            continue
        # `ev` cases on its mode, so under a variable one it is stuck.
        if t == 'ev' and ts[i + 1:i + 2] != ['nothing'] and ts[i + 1:i + 3] != ['(', 'just']:
            continue
        p = program(ts, i, fs)
        if p and any(u in fs for u in p[1:]):
            out.append(' '.join(p))
    return out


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


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--src', default='agda-impl')
    a = ap.parse_args()
    fs, found, seen = formers(a.src), [], set()
    if not fs:
        print('spelled-check: RED — no formers read off Tree.agda')
        sys.exit(1)
    for mod, path in modules(a.src):
        seen.add(mod)
        text = code(path)
        decls, unfolds = opaque_decls(text)
        for name, home in GUARDED.items():
            if mod == home and name not in decls:
                found.append(f'TRANSPARENT {name}: {path} must declare it opaque')
            if name in unfolds and mod != home:
                found.append(f'UNFOLDS {name}: {mod} in {unfolds[name]} blocks')
        for p in spelled(text, fs):
            found.append(f'SPELLED {mod}: {p}')
    for name, home in GUARDED.items():
        if home not in seen:
            found.append(f'TRANSPARENT {name}: no module {home}')
    for f in found:
        print(f'spelled-check: {f}')
    if found:
        print('spelled-check: RED — read docs/spelled-check.md')
        sys.exit(1)
    print(f'spelled-check: GREEN ({len(seen)} modules)')


if __name__ == '__main__':
    main()
