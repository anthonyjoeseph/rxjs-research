#!/usr/bin/env python3
"""copies-check: a module application copies everything the module holds.
See docs/copies-check.md.

  check-copies.py [--src D] [--budget N] [--list]
      ALIAS     no submodule is taken through an applied alias.
      WEIGHT    no application copies more definitions than the budget.
      RECORD    no `public` application takes a value written `record { … }`.
      TELESCOPE no two modules spell out the same parameters, over the shared
                budget of characters.
      FOREIGN   no parameter typed `M.R …` is opened by the `R` that `open M …`
                brings beneath it.
      PRODUCT   no product of `Set₁` a copied module defines is passed as an
                argument: two copies' are compared by contents.
      TUPLE     no `where` binds a tuple of three parts or more unsigned.
  --list      every application over a tenth of the budget, heaviest first.
"""
import argparse
import os
import re
import sys

BUDGET = 1700
SHARED = 600
HEAD = re.compile(r'^(\s*)(?:private\s+|instance\s+)?(open\s+)?module\s+([^\s(){}]+)(.*)$')
OPEN = re.compile(r'^(\s*)(?:private\s+)?open\s+(?!import\b|module\b)([^\s(){};]+)(.*)$')
SIG = re.compile(r'^\s*(?:field\s+)?(?:[^\s(){}:=;]+\s+)*[^\s(){}:=;]+\s+:\s')
IMPORTED = re.compile(r'open import\s+(\S+)')
RECORD = re.compile(r'^\s*([^\s(){}:=;]+)\s+=\s+record\b', re.M)
BLOCK = re.compile(r'^\s*(?:private|opaque|abstract|instance|mutual|postulate|field|unfolding\b.*|(?:record|data)\b.*\bwhere)\s*$')
LARGE = re.compile(r'^(\s*)([^\s(){}:=;]+)\s+:\s.*(?:→|:)\s*Set[₁₂ω]\s*$')
BINDS = re.compile(r'^\s*(?:where\s+)?([^\s(){}:=;,]+)\s+=\s+(.*)$')
SIGNS = re.compile(r'^\s*(?:where\s+)?((?:[^\s(){}:=;,]+\s+)+):\s')
DIRECTIVE = re.compile(r'^(?:using|hiding|renaming|public)\b')


def code(path):
    s = open(path, encoding='utf-8').read()
    s = re.sub(r'\{-.*?-\}', lambda m: '\n' * m.group(0).count('\n'), s, flags=re.S)
    return re.sub(r'(?<![^\s(){};])--+(?=\s|$)[^\n]*', '', s)


def indent(line):
    return len(line) - len(line.lstrip())


class Mod:
    """A module: its own signatures, its submodules, and what it applies."""

    def __init__(self, name, parent, where):
        self.name, self.parent, self.where = name, parent, where
        self.sigs, self.subs, self.apps, self.imports = 0, {}, [], []
        self.params, self.line = set(), 0
        # The indents of its declarations, a block's among them, each with
        # whether it is private; a `where`'s are none of them.
        self.levels, self.carried = [], True
        self.products = []

    def path(self):
        return self.name if self.parent is None else self.parent.path() + '.' + self.name


class App:
    """One application: `module name = target args`, or `open target args`.
    `carried` where a copy of its module copies it too: private names are not."""

    def __init__(self, name, target, args, public, line, carried):
        self.args = set(re.findall(r'[^\s(){};]+', re.split(r'\s(?:using|hiding|renaming|public)\b', args)[0]))
        self.name, self.target, self.public, self.line = name, target, public, line
        self.carried = carried and (public or name is not None)


def parameters(telescope):
    """The explicit parameters of a telescope, `(x : T)` each, spaces normalised."""
    out, depth, start = set(), 0, 0
    for i, ch in enumerate(telescope):
        if ch in '({':
            start = i if depth == 0 else start
            depth += 1
        elif ch in ')}' and depth:
            depth -= 1
            text = re.sub(r'\s+', ' ', telescope[start:i + 1])
            if depth == 0 and re.match(r'\([^(){}:]+ : ', text):
                out.add(text)
    return out


def logical(lines, i, stop):
    """The declaration starting at line `i`: it and its deeper lines, up to `stop`."""
    k, out = indent(lines[i]), lines[i]
    j = i
    while not re.search(stop, out) and j + 1 < len(lines) and (not lines[j + 1].strip() or indent(lines[j + 1]) > k):
        j += 1
        out += ' ' + lines[j].strip()
    return out


def split(text, seps):
    """`text` cut at the separators outside every bracket."""
    out, depth = [''], 0
    for t in re.split(r'([\s(){}])', text):
        depth += (t in ('(', '{')) - (t in (')', '}'))
        if depth == 0 and t in seps:
            out.append('')
        else:
            out[-1] += t
    return out


def unwrap(text):
    text = text.strip()
    while text.startswith('(') and text.endswith(')') and len(split(text[1:-1], ())) == 1:
        depth = 0
        for i, ch in enumerate(text):
            depth += (ch == '(') - (ch == ')')
            if depth == 0:
                break
        if i < len(text) - 1:
            break
        text = text[1:-1].strip()
    return text


def product(lines, i, name):
    """The arity of the type signed at line `i` where its clause is a product, else 0."""
    k = indent(lines[i])
    for j in range(i + 1, len(lines)):
        if lines[j].strip() and indent(lines[j]) < k:
            return 0
        if indent(lines[j]) == k and lines[j].split()[:1] == [name]:
            head, _, body = logical(lines, j, r'$^').partition(' = ')
            args = [a for a in split(' '.join(head.split()[1:]), (' ',)) if a and not a.startswith('{')]
            return len(args) if len(split(unwrap(body), ('×',))) > 1 else 0
    return 0


def unsaturated(text, name, arity):
    """Whether `text` passes `name` on short of its `arity` arguments, outside its own declaration."""
    for m in re.finditer(r'(?<![^\s(){}])' + re.escape(name) + r'(?![^\s(){}])', text):
        line = text[text.rfind('\n', 0, m.start()) + 1:m.start()]
        if not line.strip():
            continue
        n, rest = 0, text[m.end():text.find('\n', m.end())]
        for a in split(rest.partition(')')[0] if rest.count('(') < rest.count(')') and '(' not in rest.partition(')')[0] else rest, (' ',)):
            if not a or a.startswith('{'):
                continue
            if not re.match(r'[\w(]', a) or a[0] == 'λ':
                break
            n += 1
        if n < arity:
            return True
    return False


def tuples(path):
    """The `where` tuples of three parts or more bound without a signature: (name, line)."""
    lines = code(path).split('\n')

    def at(x):
        return len(re.match(r'\s*(?:where\s+)?', x).group(0))

    def signed(name, i):
        """Whether the block holding line `i` signs `name` above it."""
        k = at(lines[i])
        for x in reversed(lines[:i]):
            m = SIGNS.match(x) if at(x) == k else None
            if m and name in m.group(1).split():
                return True
            if x.strip() and (at(x) < k or x.lstrip().startswith('where ')):
                return False
        return False

    for i, line in enumerate(lines):
        m = BINDS.match(line)
        if m and not line.lstrip().startswith(('let ', 'in ', 'record ')):
            body = unwrap(logical(lines, i, r'$^').partition(' = ')[2])
            if len(split(body, (',',))) >= 3 and not body.startswith(('λ', 'let ')) and not signed(m.group(1), i):
                yield m.group(1), i + 1


def parse(mod, path):
    root = Mod(mod, None, path)
    stack = [(-1, root)]
    lines, past = code(path).split('\n'), 0
    for i, line in enumerate(lines):
        # A header's own continuation lines declare nothing.
        if not line.strip() or i < past:
            continue
        k = indent(line)
        while stack[-1][0] >= k and len(stack) > 1:
            stack.pop()
        cur = stack[-1][1]
        if not cur.levels:
            cur.levels = [[k, False, -1]]
        while len(cur.levels) > 1 and k <= cur.levels[-1][2]:
            cur.levels.pop()
        if cur.levels[-1][0] is None:
            cur.levels[-1][0] = k
        ours = k == cur.levels[-1][0]
        shown = ours and not cur.levels[-1][1] and not line.lstrip().startswith('private ')
        if BLOCK.match(line):
            if ours:
                hidden = cur.levels[-1][1] or line.strip() == 'private'
                cur.levels.append([None, hidden, k])
            continue
        m = IMPORTED.search(line)
        if m:
            cur.imports.append(m.group(1))
            continue
        m = HEAD.match(line)
        if m:
            text = logical(lines, i, r'\bwhere\b|(?<=\s)=\s')
            if re.search(r'\bwhere\b', text) and not re.search(r'\s=\s.*\bwhere\b', text):
                past = i + 1
                while not re.search(r'\bwhere\b', ' '.join(lines[i:past])):
                    past += 1
                if m.group(3) == mod:
                    continue
                sub = Mod(m.group(3), cur, path)
                sub.params, sub.line = parameters(text[m.end(3):]), i + 1
                sub.carried = shown
                cur.subs[sub.name if sub.name != '_' else f'_{i}'] = sub
                stack.append((k, sub))
            else:
                t = re.search(r'\s=\s+([^\s(){}]+)\s*(.*)$', logical(lines, i, r'$^'))
                if t and t.group(2) and not DIRECTIVE.match(t.group(2)):
                    cur.apps.append(App(m.group(3), t.group(1), t.group(2), bool(m.group(2)) and ' public' in t.group(2), i + 1, shown))
            continue
        m = OPEN.match(line)
        if m:
            rest = logical(lines, i, r'$^')[m.end(2):].strip()
            if rest and not DIRECTIVE.match(rest):
                cur.apps.append(App(None, m.group(2), rest, bool(re.search(r'\bpublic\b', rest)), i + 1, shown))
            continue
        if shown and SIG.match(line):
            cur.sigs += 1
            m = LARGE.match(logical(lines, i, r'$^'))
            n = product(lines, i, m.group(2)) if m else 0
            if n:
                cur.products.append((m.group(2), n, i + 1))
    return root


class Tree:
    def __init__(self, src):
        self.files, self.weights, self.top = {}, {}, {}
        for root, dirs, files in os.walk(src):
            dirs[:] = [d for d in dirs if not d.startswith('_')]
            for f in sorted(files):
                if f.endswith('.agda'):
                    p = os.path.join(root, f)
                    name = os.path.relpath(p, src)[:-5].replace(os.sep, '.')
                    self.files[name] = parse(name, p)
        self.busy, self.found, self.members = set(), {}, {}

    def member(self, m, name):
        """Submodule `name` of `m`: its own, an instance, or re-exported."""
        key = (id(m), name)
        if key not in self.members:
            self.members[key] = None
            self.members[key] = self.search(m, name)
        return self.members[key]

    def search(self, m, name):
        if name in m.subs:
            return m.subs[name]
        for a in m.apps:
            if a.name == name:
                return self.target(m, a)
        for a in m.apps:
            if a.public:
                t = self.target(m, a)
                r = t and self.member(t, name)
                if r:
                    return r
        for s in m.subs.values():
            if s.name == '_' and name in s.subs:
                return s.subs[name]
        return None

    def target(self, m, a):
        key = (id(m), a.line)
        if key in self.found:
            return self.found[key]
        if key in self.busy:
            return None
        self.busy.add(key)
        r = self.resolve(m, a.target)
        self.busy.discard(key)
        if r or not self.busy:
            self.found[key] = r
        return r

    def resolve(self, m, path):
        parts = path.split('.')
        at, scope = None, m
        while scope is not None and at is None:
            at = self.member(scope, parts[0]) or self.opened(scope, parts[0])
            if at is None and scope.parent is None:
                for imp in scope.imports:
                    f = self.files.get(imp)
                    at = f and self.member(f, parts[0])
                    if at:
                        break
            scope = scope.parent
        for q in parts[1:]:
            at = at and self.member(at, q)
        return at

    def opened(self, m, name):
        for a in m.apps:
            if a.name is None:
                t = self.target(m, a)
                r = t and self.member(t, name)
                if r:
                    return r
        return None

    def weight(self, m):
        """The definitions an application of `m` copies: its own, and those of every instance inside it."""
        if id(m) in self.weights:
            return self.weights[id(m)]
        self.weights[id(m)] = 0
        n = m.sigs + sum(self.weight(s) for s in m.subs.values() if s.carried)
        for a in m.apps:
            if not a.carried:
                continue
            t = self.target(m, a)
            n += self.weight(t) if t else 0
        self.weights[id(m)] = n
        return n

    def copies(self):
        """How many applications copy each module, by identity."""
        n = {}

        def reach(m, seen):
            if id(m) not in seen:
                seen.add(id(m))
                for s in m.subs.values():
                    if s.carried:
                        reach(s, seen)
                for a in m.apps:
                    t = a.carried and self.target(m, a)
                    if t:
                        reach(t, seen)
        for root in self.files.values():
            for m in self.walk(root):
                for a in m.apps:
                    seen, t = set(), self.target(m, a)
                    if t:
                        reach(t, seen)
                    for x in seen:
                        n[x] = n.get(x, 0) + 1
        return n

    def walk(self, m):
        yield m
        for s in m.subs.values():
            yield from self.walk(s)


def aliased(m, a):
    """The applied alias of the same file that `a` takes its module through."""
    parts = a.target.split('.')
    scope = m
    while len(parts) > 1 and scope is not None:
        for b in scope.apps:
            if b.name == parts[0]:
                return b
        if parts[0] in scope.subs:
            return None
        scope = scope.parent
    return None


def foreign(m):
    """The parameters typed by a module's record and opened by its copy: (name, type, line)."""
    for text in sorted(m.params):
        t = re.match(r'\(([^(){}:]+) : ([^\s(){}]+)\.([^\s(){}.]+)', text)
        if t and any(a.name is None and a.target == t.group(2) for a in m.apps):
            for a in m.apps:
                if a.name is None and a.target == t.group(3) and a.args & set(t.group(1).split()):
                    yield t.group(1), f'{t.group(2)}.{t.group(3)}', a.line


def twins(tree):
    """Per module, the one it shares the most characters of parameters with."""
    mods = [m for r in tree.files.values() for m in tree.walk(r) if sum(map(len, m.params)) > SHARED]
    for m in mods:
        n, t = max(((sum(map(len, m.params & o.params)), o) for o in mods if o is not m),
                   key=lambda p: p[0], default=(0, None))
        if n > SHARED:
            yield m, t, n


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--src', default='agda-impl')
    ap.add_argument('--budget', type=int, default=BUDGET)
    ap.add_argument('--list', action='store_true')
    a = ap.parse_args()
    tree, found, rows = Tree(a.src), [], []
    copies = tree.copies()
    for root in tree.files.values():
        text = code(root.where)
        for name, line in tuples(root.where):
            found.append(f'TUPLE {root.where}:{line}: {name} has no signature')
        for m in tree.walk(root):
            for name, arity, line in m.products if copies.get(id(m), 0) > 1 else ():
                if unsaturated(text, name, arity):
                    found.append(f'PRODUCT {root.where}:{line}: {name} is passed as an argument, and {copies[id(m)]} applications copy it')
        records = set(RECORD.findall(text))
        for m in tree.walk(root):
            for v, t, line in foreign(m):
                found.append(f'FOREIGN {root.where}:{line}: {v} is typed by {t} and opened by a copy of it')
            for x in m.apps:
                at = f'{root.where}:{x.line}: {x.target}'
                for v in sorted(x.args & records) if x.public else ():
                    found.append(f'RECORD {at} … {v}, where {v} = record …')
                t = tree.target(m, x)
                w = tree.weight(t) if t else 0
                rows.append((w, at))
                b = aliased(m, x)
                if b:
                    found.append(f'ALIAS {at}, where {b.name} = {b.target} …')
                if w > a.budget:
                    found.append(f'WEIGHT {at} copies about {w} definitions')
    for m, t, n in twins(tree):
        found.append(f'TELESCOPE {m.where}:{m.line}: {m.name} repeats {n} characters of {t.name}\'s parameters ({t.where})')
    if a.list:
        for w, s in sorted(rows, reverse=True):
            if w * 10 > a.budget:
                print(f'{w:6} {s}')
        return
    for f in sorted(found):
        print(f'copies-check: {f}')
    if found:
        print('copies-check: RED — read docs/copies-check.md')
        sys.exit(1)
    if not tree.files:
        print(f'copies-check: RED — no module under {a.src}')
        sys.exit(1)
    print(f'copies-check: GREEN ({len(rows)} applications in {len(tree.files)} modules)')


if __name__ == '__main__':
    main()
