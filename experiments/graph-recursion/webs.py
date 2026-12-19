#!/usr/bin/env python3
"""Finite partial webs. These judgments do not assume beta soundness on a core."""
import itertools
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'small-census'))
from template import parse

F = frozenset
EMPTY = F()
I = 'λx.x'
J = 'λx.x (x x)'
H = 'λu v i.i'
L = 'λy.y (y (λu v.y))'
A = f'{L} ({J})'
U = f'({A}) ({A})'
B = f'λy k.k (y ({U}) ({U}) ({I}) ({H})) (y (y (λu v.y) ({I})) k)'
Y = f'λf.({B}) ({B}) (λw.f)'
ALT = f'{L} ({I})'
TERMS = list(map(parse, (U, Y, f'({ALT}) ({ALT})')))
# Closed expressions stay unchanged under an extra environment. In particular
# the two copies of U need only one evaluation per web.
CLOSED = {parse(s) for s in (I, J, U, H, B)}
ROW3 = parse('λt y z.y (y (λu.y) t)')[1]
ROW4 = parse('λt y z.y (λu.y) (y t)')[1]


def subsets(names):
    row = [EMPTY]
    for n in names:
        row += [p | {n} for p in row]
    return row


class Core:
    def __init__(self, names, arrows):
        self.cache = {}
        self.names = F(names)
        self.edges = {t: (F(d), u) for t, (d, u) in arrows.items()}
        assert len(set(self.edges.values())) == len(self.edges)
        assert all(t in self.names and d <= self.names and u in self.names
                   for t, (d, u) in self.edges.items())

    def ap(self, x, *args):
        for y in args:
            x = F(u for v, (d, u) in self.edges.items() if v in x and d <= y)
        return x

    def evaluate(self, term, env=()):
        if self.cache is not None and term in CLOSED:
            if term not in self.cache:
                self.cache[term] = self.raw(term, ())
            return self.cache[term]
        return self.raw(term, env)

    def raw(self, term, env):
        if term[0] == 'v':
            return env[term[1]]
        if term[0] == 'a':
            return self.ap(self.evaluate(term[1], env), self.evaluate(term[2], env))
        return F(v for v, (d, u) in self.edges.items()
                 if u in self.evaluate(term[1], (d,) + env))

    def common(self):
        # Directly enumerate every set satisfying the domain and result laws.
        a = self.edges
        total = EMPTY
        for pool in subsets(a):
            if ({a[t][1] for t in pool} == pool and
                all(t in a[t][0] <= pool and a[a[t][1]][0] == a[t][0] and
                    all(a[z][0] <= a[t][0] for z in a[t][0]) for t in pool)):
                total |= pool
        return total

    def install(self, s, m):
        # Independent symbolic names for a singleton extension in §5.
        assert m >= 1
        edges = self.edges.copy()
        names = self.names | {'P', 'Q'} | set(range(m+1))
        assert len(names) == len(self.names) + m + 3
        edges['P'] = ({m}, s)
        edges['Q'] = ({'P'}, 'P')
        edges[0] = ({'Q'}, 'P')
        for k in range(1, m+1):
            edges[k] = (EMPTY, k-1)
        return Core(names, edges)

    def witnesses(self, s, n):
        # All possible §4 feedback chains at s with identity tags.
        ident = self.evaluate(parse(I))
        ans = set()
        for x in self.edges:
            v = x
            for _ in range(n+1):
                if v not in self.edges or not self.edges[v][0] <= ident:
                    break
                v = self.edges[v][1]
            else:
                if v in self.edges and x in self.edges[v][0] and self.edges[v][1] == s:
                    ans.add(x)
        return ans


def census(n):
    names = range(n)
    all_sets = subsets(names)
    edges = [None, *itertools.product(all_sets, names)]
    count = common = false_alt = tests = 0
    for choices in itertools.product(edges, repeat=n):
        pairs = {t: p for t, p in enumerate(choices) if p is not None}
        if len(pairs) != len(set(pairs.values())):
            continue
        w = Core(names, pairs)
        sig = w.common()
        u, y, mutant = map(w.evaluate, TERMS)
        assert u == sig
        if n <= 2:
            w.cache = None
            assert (u, y, mutant) == tuple(map(w.evaluate, TERMS))
        count += 1
        common += bool(sig)
        false_alt += bool(mutant - sig)
        for f in all_sets:
            base = w.ap(sig, f)
            z = base
            while True:
                t = base | w.ap(f, z)
                if t == z:
                    break
                assert z < t
                z = t
            assert w.ap(y, f) <= z
            tests += 1
    print(n, count, common, false_alt, tests)
    return false_alt


def examples():
    three = Core('pse', {'p': ('ps', 'p'), 's': ('se', 's'), 'e': ('s', 's')})
    assert three.common() == EMPTY
    z = three.evaluate(parse(I))
    assert z == F('pse')
    b = three.evaluate(ROW3, (z,))
    assert 'p' in three.ap(b, b)
    assert three.ap(F('ps'), F('ps')) == F('p')
    four = Core('vqphe', {'v': ('', 'v'), 'q': ('pq', 'v'), 'p': ('eh', 'v'),
                          'e': ('', 'q'), 'h': ('v', 'p')})
    assert four.common() == EMPTY
    for z in subsets(four.names):
        b = four.evaluate(ROW4, (z,))
        assert 'q' in b
        assert ('p' in b) == ('v' in z) == ('v' in four.ap(b, b))
    # v is the atom. a is alpha. The second alternative tests v.
    stream = Core('vatujk', {'a': ('tu', 'v'), 't': ('a', 'j'), 'j': ('', 'v'),
                             'u': ('', 'k'), 'k': ('v', 'v')})
    assert stream.common() == EMPTY
    for x, y in itertools.product([EMPTY, F('v'), F('a')], repeat=2):
        assert ('v' in stream.ap(F('tu'), x, y)) == ('a' in x or 'v' in y)
    assert not any(s == 'a' for d, s in stream.edges.values())
    assert not stream.ap(stream.names, *([stream.names]*3))
    for w, key in ((four, 'v'), (stream, 'a')):
        assert all(not w.witnesses(key, n) for n in range(1, 13))
        for m in range(1, 13):
            ext = w.install(key, m)
            ids = ext.evaluate(parse(I))
            assert key in ext.ap({m}, *([ids]*(m+1)), {m})
            for n in range(1, 13):
                assert ext.witnesses(key, n) == ({m} if n == m else set())
    print('row 3, row 4, stream and 288 comparisons passed')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O')
    print('size cores nonempty-common changed-tag-failures combinator-tests')
    failures = [census(n) for n in (1, 2, 3)]
    assert sum(failures) > 0
    examples()
    print('PASS')
