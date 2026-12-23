#!/usr/bin/env python3
"""find-slow: name the definition a slow module spends its time on.
See docs/time-check.md, "The module limit".

  find-slow.py [--root D] [--step S] [--slow S] [--budget S] FILE -- agda ARGS…

Agda says which module it is checking and never which definition, so this checks
prefixes of FILE in a scratch copy of the tree, halving between one that is fast
and one that is not.  A prefix ends only where the declarations before it are
complete.  Agda runs one at a time; the tree itself is only read.
"""
import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time

STEP, SLOW, BUDGET = 30, 10, 900
SIG = re.compile(r'^((?:[^\s(){}:=;]+\s+)+):(?:\s|$)')
# A block whose contents are declarations of the module around it.
OPENS = re.compile(r'^(?:private|opaque|abstract|instance)\b')
WHOLE = ('postulate', 'mutual', 'interleaved', 'record', 'data', 'unfolding', 'open', 'import', 'infix', 'infixl', 'infixr',
         'syntax', 'pattern', 'variable', 'field', 'module', 'private', 'opaque', 'abstract', 'instance', 'unquoteDecl', 'primitive')
EVENT = re.compile(r'^ *(Checking|Finished) +(\S+?)\.?(?: \(.*)?$')


def code(s):
    s = re.sub(r'\{-.*?-\}', lambda m: '\n' * m.group(0).count('\n'), s, flags=re.S)
    return re.sub(r'(?<![^\s(){};])--+(?=\s|$)[^\n]*', '', s)


def clause_of(line, names):
    """The signed name `line` is a clause of, or None; `...` is one of any."""
    words = re.findall(r'[^\s(){};]+', line.partition(' = ')[0])
    if line.startswith('...'):
        return '...'
    for n in names:
        if '_' in n.strip('_') or n.startswith('_') or n.endswith('_'):
            if all(p in words for p in n.split('_') if p):
                return n
        elif words[:1] == [n]:
            return n
    return None


def cuts(text):
    """Where a prefix may end: [(line, name)], `line` 0-based and starting the
    declaration `name`, with every one before it complete."""
    lines = code(text).split('\n')
    # A level: its indent, its module's path, the names signed and those owed a clause.
    levels, out, i = [], [], 0
    # `opening`: the block a header just began; `bare`: nothing in it yet, and
    # a prefix ending there would warn of an empty block.
    opening, bare = ('', 0), False
    while i < len(lines):
        line = lines[i]
        if not line.strip():
            i += 1
            continue
        k, body = len(line) - len(line.lstrip()), line.strip()
        if opening is not None:
            path, least = opening
            opening = None
            if k >= least:
                levels.append((k, path, set(), set()))
        while levels and levels[-1][0] > k:
            levels.pop()
        if not levels or levels[-1][0] != k:
            i += 1
            continue
        _, path, signed, owed = levels[-1]
        word = body.split()[0]
        clause = None if word in WHOLE or SIG.match(body) else clause_of(body, signed)
        if clause:
            owed.discard(clause)
            i += 1
            continue
        header, j = body, i + 1
        while j < len(lines) and (not lines[j].strip() or len(lines[j]) - len(lines[j].lstrip()) > k) and not re.search(r'\bwhere\b', header):
            header += ' ' + lines[j].strip()
            j += 1
        sig = None if word in WHOLE else SIG.match(body)
        module = re.match(r'(?:private\s+)?module\s+([^\s(){}]+)(.*)$', header)
        applied = module and re.search(r'(?:^|\s)=\s', module.group(2).partition(' where')[0])
        names = sig.group(1).split() if sig else [module.group(1)] if module else [body[:60]] if word in WHOLE else [word]
        if not bare and not any(o for _, _, _, o in levels) and not re.match(r'(?:open\s+)?import\b', body):
            out.append((i, '.'.join([path] * bool(path) + [' '.join(names)])))
        bare = body == word and bool(OPENS.match(body)) or bare and word == 'unfolding'
        if sig:
            signed.update(names)
            owed.update(names)
        if module and not applied and re.search(r'\bwhere\b', header):
            top = not levels[:-1] and not path and k == 0
            opening = (path if module.group(1) == '_' else '.'.join([path] * bool(path) + [module.group(1)]), 0 if top else k + 1)
            i = j
        elif OPENS.match(body) and body == word:
            opening = (path, k + 1)
            i += 1
        else:
            i += 1
    # The file's own module is its frame, not a declaration in it.
    return out[1:] if out and re.match(r'module\s', lines[out[0][0]]) else out


class Tries:
    """Agda over prefixes of one file, in a scratch copy of the tree."""

    def __init__(self, root, file, cmd, tmp):
        self.file, self.dir, self.cmd = file, os.path.join(tmp, 'tree'), cmd
        self.lines = open(os.path.join(root, file), encoding='utf-8').read().split('\n')
        shutil.copytree(root, self.dir, ignore=shutil.ignore_patterns('MAlonzo', '*.log'))
        self.mod, self.runs = re.sub(r'\.agda$', '', file).replace('/', '.'), 0

    def __call__(self, line, limit):
        """(seconds of its own, how it ended): 'ok', 'error', or 'slow' past `limit`."""
        with open(os.path.join(self.dir, self.file), 'w', encoding='utf-8') as f:
            f.write('\n'.join(self.lines[:line]) + '\n')
        self.runs += 1
        p = subprocess.Popen(self.cmd + ['-v', 'import.chase:2', self.file], cwd=self.dir, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        start, slow, log = [], [], []

        def watch():
            while p.poll() is None:
                time.sleep(0.1)
                if start and time.monotonic() - start[0] > limit:
                    slow.append(True)
                    p.kill()
                    return
        threading.Thread(target=watch, daemon=True).start()
        for raw in p.stdout:
            text = raw.decode('utf-8', 'replace').rstrip('\n')
            log.append(text)
            m = EVENT.match(text)
            # Its own time runs from the last import checked, or its own start.
            if m and (m.group(1) == 'Finished') != (m.group(2) == self.mod):
                start[:] = [time.monotonic()]
        code_, took = p.wait(), time.monotonic() - start[0] if start else 0
        if slow or any('Heap exhausted' in x or 'heap overflow' in x.lower() for x in log[-5:]):
            return took, 'slow'
        self.log = log
        return took, 'ok' if code_ == 0 else 'error'


def search(tries, points, end, step, slow, budget, say):
    """The declaration whose prefix runs `slow` seconds past the one before it:
    (index, seconds, whether it was stopped), or None."""
    began = time.monotonic()
    points = points + [(end, None)]
    lo, hi = 0, len(points) - 1
    base, how = tries(points[0][0], budget)
    if how != 'ok':
        raise RuntimeError('the module\'s imports alone do not check:\n  ' + '\n  '.join(getattr(tries, 'log', [])[-6:]))
    say(f'{base:6.1f}s  its imports')
    bad, cap, last = set(), base + step, None
    while lo < len(points) - 1:
        if time.monotonic() - began > budget:
            say(f'stopped after {budget:.0f}s, between lines {points[lo][0] + 1} and {points[hi][0]}')
            return None
        inner = [x for x in range(lo + 1, hi) if x not in bad]
        if not inner and last and last[0] - base >= slow:
            return lo, last[0] - base, last[1]
        # With no cut left between them, `hi` is timed against `lo` itself.
        mid = min(inner, key=lambda x: abs(2 * x - lo - hi)) if inner else hi
        cap = cap if inner else base + step
        took, how = tries(points[mid][0], cap)
        skip = how == 'error' and points[mid][1]
        say(f'{took:6.1f}s{"+" if how == "slow" else " "} to line {points[mid][0]}' + ('  (does not check there, skipped)' if skip else ''))
        if skip:
            bad.add(mid)
            hi = hi if inner else len(points) - 1
        elif how == 'slow':
            hi, last = mid, (took, True)
        elif not inner and took - base >= slow:
            return lo, took - base, False
        else:
            # Fast so far; past a step that was not the slow one, the rest is unknown again.
            lo, base = mid, took
            if not inner:
                hi, last, cap = len(points) - 1, None, base + step
    return None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--root', default='.')
    ap.add_argument('--step', type=float, default=STEP)
    ap.add_argument('--slow', type=float, default=SLOW)
    ap.add_argument('--budget', type=float, default=BUDGET)
    ap.add_argument('--cuts', action='store_true', help='print where a prefix may end, and run nothing')
    ap.add_argument('file')
    ap.add_argument('cmd', nargs=argparse.REMAINDER)
    a = ap.parse_args()
    text = open(os.path.join(a.root, a.file), encoding='utf-8').read()
    points = cuts(text)
    if a.cuts:
        for line, name in points:
            print(f'{line + 1}: {name}')
        return 0
    if not points:
        print(f'find-slow: {a.file} declares nothing')
        return 1
    cmd = a.cmd[1:] if a.cmd[:1] == ['--'] else a.cmd

    def say(s):
        print(f'find-slow: {s}', flush=True)

    say(f'{a.file}: checking prefixes, {len(points)} places to cut')
    with tempfile.TemporaryDirectory(prefix='find-slow-') as tmp:
        tries = Tries(a.root, a.file, cmd, tmp)
        try:
            found = search(tries, points, len(text.split('\n')), a.step, a.slow, a.budget, say)
        except RuntimeError as e:
            say(e)
            return 1
    if not found:
        say(f'no one declaration takes {a.slow:.0f}s: the time is spread over the module')
        return 1
    at, took, stopped = found
    line, name = points[at]
    say(f'SLOW  {a.file}:{line + 1}: {name} ({"over " if stopped else ""}{took:.0f}s, {tries.runs} tries)')
    return 0


if __name__ == '__main__':
    sys.exit(main())
