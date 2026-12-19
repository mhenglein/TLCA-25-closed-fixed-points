"""Match the last normal cases and check the open beta reductions of the note.

Only the note supplies induction over arbitrary powers and reducts.
The open equations here concern arbitrary terms, not just a few iterates.
"""
import argparse
from collections import Counter
from functools import lru_cache
from pathlib import Path

from normal14 import L, census, check, decode, key, tag
from arrows14 import scheme, separation
import forms12
import redexes13 as R

C = tag.C


def parse(s, **terms):
    return tag.to_check(forms12.parse(s, ('p', 't', 'w'), {a: census(b) for a, b in terms.items()}))


def wh(t):
    h, args = R.spine(t)
    if R.is_lam(h) and args:
        u = L.inst(h[0], args[0])
        check(census(u) == C.beta(census(h[0]), census(args[0])), 'substitution mismatch')
        return R.rebuild(u, args[1:])


def forward(start, end):
    """Find a positive reduction witness by congruence and weak head steps."""
    @lru_cache(maxsize=5000)
    def go(u, v, budget):
        if u == v:
            return 0
        if not budget or L.node(u) > 1500:
            return None
        if R.is_lam(u) and R.is_lam(v):
            return go(u[0], v[0], budget)
        if R.is_app(u) and R.is_app(v):
            left = go(u[0], v[0], budget)
            if left is not None:
                right = go(u[1], v[1], budget-left)
                if right is not None:
                    return left+right
        if R.is_app(u):
            nxt = wh(u)
            if nxt is not None:
                result = go(nxt, v, budget-1)
                if result is not None:
                    return result+1
        return None
    answer = go(start, end, 24)
    go.cache_clear()
    return answer


# With p arbitrary, the one-step rows reduce F p and the two-step rows
# reduce F (F p). D, E and A use the preceding iterate G as in the note.
ONCE = {
    25: 'λy.y y (D (p (λz.y)))',
    26: 'λy.y y (p (λz.y) D)',
    35: 'λy.y (λz u.y z) (λz.D)',
    36: 'λy.y (λz u v.y z) D',
    37: 'λy.y y D (p (λz.y))',
    38: 'λy.y y (p (λz.y)) D',
    40: 'λy.y A y (λz u.u)',
    41: 'λy.y A y (λz u.z)',
    49: 'λy z.y (λu v.y u) D',
    50: 'λy z.y y D (λu v.v)',
    51: 'λy z.y y D (λu v.u)',
}
TWICE = {
    17: 'λy.y (y y D)',
    21: 'λy.y (y y D)',
    24: 'λy.y (y y D)',
    27: 'λy.y (y y) (y D)',
    28: 'λy.y A y',
    29: 'λy.y A (λz.y (λu.p (λv a.y)))',
    31: 'λy.y y (λz.D)',
    33: 'λy.y (y (λz.y) D) y',
    39: 'λy.y (y (λz.y) E) y D',
    48: 'λy z.y A (λu.y (p (λv a.y)))',
}
WRAPPED = {28, 29, 40, 41, 48}


def unit(i, f):
    g = (f, 0) if i in TWICE else 0
    t = (TWICE if i in TWICE else ONCE)[i]
    target = parse(t, D=(g, g), E=(0, 0), A=(g, (L.shift(g, 1),)))
    steps = forward((f, g), target)
    check(steps is not None, (i, R.show(target)))
    evidence = [str(steps)]
    if i == 26:
        extra = forward(((f, 0), (2,)), parse('t (p (λa b.t) (p p))'))
        check(extra is not None, i)
        evidence.append(f'inert:{extra}')
    if i in TWICE:
        h = f, 2
        base = census((h, (L.shift(h, 1),) if i in WRAPPED else h))
        if i == 21:
            q = C.head_normalize(base, 200, 2000)
            check(q is not None and q != C.LOOP and C.spine(q)[:2] == (0, ('v', 2)), i)
            evidence.append('head-w')
        else:
            nf = C.normalize(base, 400, 4000)
            check(nf is not None and C.free_in(nf, 2), f'base {i}')
            evidence.append(f'nf:{C.size(nf)}')
    return ('wrapped-call' if i in WRAPPED else 'self-call'), ','.join(evidence)


def other(i, f):
    g = f, 0
    eqs = []
    if i in (19, 20):
        arg = 'λz.y (λu.z)' if i == 19 else 'λz u.y z'
        eqs = [('G (λz.t)', 't'), ('F G', 'λy.y (G ('+arg+'))'),
               ('F w', 'λy.y (w (λz.w) ('+arg+'))')]
    elif i == 42:
        eqs = [('G', 'λy z.z (p p (y (λu v.z)))'),
               ('G G (λv.t)', 't'),
               ('G G', 'λz.z (p p (λu.u (p p (λv.z))))'),
               ('(F G) (F G)', 'λz.z (G G (λu.u z))')]
    elif i == 43:
        eqs = [('G', 'λy z.y (p (p (z (λu v.y))))'),
               ('G (G t)', 'λz.t (p (p (p (p (z (λu v.G t))) (λu v.t))))')]
    elif i in (45, 46):
        q = '(λu v.v)' if i == 45 else '(λu v.u)'
        eqs = [('G', 'λy z.y (p (p z)) '+q),
               ('G (G t)', 'λz.t (p (p (p (p z)))) '+q+' '+q)]
    elif i in (52, 54):
        eqs = [('G (G (λu.t))', 'λa b.t (p (p (λv.G (λu.t))))')]
        if i == 52:
            eqs += [('G', 'λy z u.y y (p (p (λv.z)))'),
                    ('G (λu.t)', 'λa b.t (p (p (λv.a)))')]
        else:
            eqs += [('G', 'λy z u.y (λv.y) (p (p z))'),
                    ('G (λu.t)', 'λa b.t (p (p a))'),
                    ('G (G t)', 'λa b.t (λv.t) (p (p (λv.G t)))')]
    check(eqs, f'unhandled {i}')
    proof = []
    for before, after in eqs:
        n = forward(parse(before, F=f, G=g), parse(after, F=f, G=g))
        check(n is not None, f'{i}: {before} to {after}')
        proof.append(str(n))
    return ('single-call' if i in (19, 20) else 'nested'), ','.join(proof)


def pending(results):
    with (results / 'normal-baseline.tsv').open() as src:
        next(src)
        for i, line in enumerate(src, 1):
            idx, c, name = line.rstrip().split('\t')
            f = decode(c)
            check(i == int(idx) and key(R.parse(name)) == c and R.show(f) == name, c)
            yield i, c, f


def run(results, dest):
    count = Counter()
    lines = []
    for i, c, f in pending(results):
        kind = scheme(f)
        if kind != '-':
            route, details = 'arrows', kind
        elif i in ONCE or i in TWICE:
            route, details = unit(i, f)
        else:
            route, details = other(i, f)
        final = 'Lemma-O' if i == 42 else separation(f)
        check(final != '-', i)
        count[route, final] += 1
        lines.append((i, c, route, details, final))
    check(len(lines) == len({r[1] for r in lines}) == 54, 'coverage')
    with dest.open('w') as out:
        print('id', 'prefix', 'need', 'check', 'separation', sep='\t', file=out)
        for line in lines:
            print(*line, sep='\t', file=out)
    print('last normal', sorted(count.items()))


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('results', type=Path)
    ap.add_argument('dest', type=Path)
    args = ap.parse_args()
    run(args.results, args.dest)
