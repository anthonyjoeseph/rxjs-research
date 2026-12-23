#!/usr/bin/env python3
"""agda-clock: run Agda, time each module, and stop at one over its limit.
See docs/time-check.md, "The module limit".

  agda-clock.py [--limit SECONDS] -- agda ARGS…

A module is charged its own time, its imports' left out.  Agda's exit code is
passed through; a module over the limit ends the run with exit 1, named, and
`find-slow.py` then names the definition.
"""
import argparse
import os
import re
import subprocess
import sys
import threading
import time

EVENT = re.compile(r'^ *(Checking|Finished) +(\S+?)\.?(?: \(.*)?$')
LOADING = re.compile(r'^ *Loading +\S+ \(')


class Clock:
    def __init__(self):
        self.stack, self.own, self.at = [], {}, time.monotonic()

    def charge(self):
        now = time.monotonic()
        if self.stack:
            self.own[self.stack[-1]] = self.own.get(self.stack[-1], 0) + now - self.at
        self.at = now

    def event(self, kind, mod):
        """-> the seconds a module ended with, or None."""
        self.charge()
        if kind == 'Checking':
            self.stack.append(mod)
            self.own.setdefault(mod, 0)
        elif mod in self.stack:
            while self.stack.pop() != mod:
                pass
            return self.own[mod]


def plain(cmd):
    """`cmd` without its file, its profiling, or its warnings as errors: a prefix of a module warns."""
    out = []
    for w in cmd[:-1]:
        if w == 'error' and out[-1:] == ['-W']:
            out.pop()
        elif not w.startswith('--profile'):
            out.append(w)
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--limit', type=float, default=120)
    ap.add_argument('cmd', nargs=argparse.REMAINDER)
    a = ap.parse_args()
    cmd = a.cmd[1:] if a.cmd[:1] == ['--'] else a.cmd
    p = subprocess.Popen(cmd + ['-v', 'import.chase:2'], stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    clock, lock, over = Clock(), threading.Lock(), []

    def watch():
        while p.poll() is None:
            time.sleep(0.2)
            with lock:
                clock.charge()
                top = clock.stack[-1] if clock.stack else None
                if top and clock.own[top] > a.limit:
                    over.append(top)
                    p.kill()
                    return

    threading.Thread(target=watch, daemon=True).start()
    out = sys.stdout.buffer
    for raw in p.stdout:
        line = raw.decode('utf-8', 'replace').rstrip('\n')
        if LOADING.match(line):
            continue
        m = EVENT.match(line)
        took = None
        if m:
            with lock:
                took = clock.event(*m.groups())
        if m and m.group(1) == 'Finished':
            if took is not None:
                out.write(f'module-clock {took:7.1f}s  {m.group(2)}\n'.encode())
        else:
            out.write(raw)
        out.flush()
    code = p.wait()
    if over:
        print(f'agda-clock: MODULE OVER LIMIT  {over[0]}: not done after {a.limit:.0f}s of its own')
        file = over[0].replace('.', '/') + '.agda'
        if os.path.exists(file):
            print('agda-clock: finding the definition', flush=True)
            subprocess.run([os.path.join(os.path.dirname(os.path.abspath(__file__)), 'find-slow.py'), file, '--', *plain(cmd)])
        print('agda-clock: RED — read docs/time-check.md, "The module limit"')
        return 1
    return code if code >= 0 else 1


if __name__ == '__main__':
    sys.exit(main())
