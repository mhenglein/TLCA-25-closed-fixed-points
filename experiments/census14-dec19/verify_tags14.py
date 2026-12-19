"""Verify TAG-N successes from proposed claim sets and proposed flow sets.

Only the producers use need.py derivations and tagneed.py's flow rules.
The checks below work on the operator-audit term representation.
"""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import time

from baseline14 import R, table
from normal14 import L, PARTS, census, check, decode, tag
from final14 import rows
import paths14

G, W = 1000, 1001
FRESH = 2000


def renamed(a, b):
    """A bijection on inert free names, preserving binders and g,w."""
    left, right = {}, {}

    def compare(x, y, d):
        if isinstance(x, int) or isinstance(y, int):
            if not isinstance(x, int) or not isinstance(y, int):
                return False
            u, v = x-d, y-d
            if min(u, v) < 0 or u in (G, W) or v in (G, W):
                return u == v
            return left.setdefault(u, v) == v and right.setdefault(v, u) == u
        if len(x) != len(y):
            return False
        if len(x) == 1:
            return compare(x[0], y[0], d+1)
        return compare(x[0], y[0], d) and compare(x[1], y[1], d)
    return compare(a, b, 0)


def derives(t, goal, claims, fresh=FRESH, nest=0):
    """Open head binders with fresh free names. Look for an actual witness."""
    for _ in range(600):
        h, args = R.spine(t)
        if isinstance(h, int):
            if h == W:
                return True
            if h == G:
                # Only H may leave unapplied arguments. Reduction of
                # operands is optional, and may not cross the opaque g.
                u = h
                for i in range(len(args)+1):
                    for p, kind in claims:
                        if kind == 'H' or (goal == 'N' and i == len(args)):
                            if renamed(u, p):
                                return True
                    if i < len(args):
                        a = args[i]
                        nf = R.normalize(a, 200, 300)
                        u = (u, nf if nf is not None else a)
                return False
            return (goal == 'N' and nest < 6
                    and any(derives(a, goal, claims, fresh, nest+1) for a in args))
        if not args:
            t = L.inst(h[0], fresh)
            fresh += 1
        else:
            t = R.rebuild(L.inst(h[0], args[0]), args[1:])
        if L.node(t) > 500:
            break
    return False


def fill(t, value, depth=0):
    if isinstance(t, int):
        return L.shift(value, depth) if t == G+depth else t
    return tuple(fill(u, value, depth + (len(t) == 1)) for u in t)


def need(f, claims):
    if ((f, G), 'N') not in claims or not 1 <= len(claims) <= 10:
        return False
    for p, goal in claims:
        if goal not in ('N', 'H') or any(x > G for x in R.E.frees(p)):
            return False
        if not derives(fill(p, W), goal, ()):
            return False
        if not derives(fill(p, (f, G)), goal, claims):
            return False
    return True


def certificate(f):
    path = paths14.search(tag.N, census(f))
    return [(tag.to_check(p), goal) for p, goal in path] if path else []


def ddp(f):
    d = L.lam(2, (f, ((1, 1), 0)))
    return (d, d), 0


def no_omega(m, flow):
    """Check the inclusions on raw tree positions, then exclude Omega."""
    terms = {}
    uses = {}
    op = {}
    arg = {}
    labels = {}

    def walk(t, env):
        i = len(terms)
        terms[i] = t
        if isinstance(t, int):
            if t < len(env):
                uses[env[t]].add(i)
        elif len(t) == 1:
            uses[i] = set()
            labels[i] = walk(t[0], (i,) + env)
        else:
            op[i] = walk(t[0], env)
            arg[i] = walk(t[1], env)
        return i

    walk(m, ())
    if len(terms) != len(flow) or any(i not in flow[i] for i in terms):
        return False
    for a in op:
        for k in flow[op[a]]:
            if k in labels:
                if not flow[labels[k]] <= flow[a]:
                    return False
                if any(not flow[arg[a]] <= flow[u] for u in uses[k]):
                    return False

    def possible_delta(k):
        names = uses[k]
        body = terms[labels[k]]
        if not names or R.is_lam(body):
            return False
        h, args = R.spine(body)
        if h == 0:
            if len(args) != 1:
                return False
            a, = args
            if R.is_lam(a) or 0 not in R.E.frees(a):
                return False
            if a != 0 and R.spine(a)[0] == 0:
                return False
            return bool(names & flow[arg[labels[k]]])
        return any(j in op and names & flow[op[j]] and names & flow[arg[j]]
                   for j in flow[labels[k]])

    delta = {k for k in labels if possible_delta(k)}
    for a in op:
        for j in flow[op[a]]:
            if j in op and delta & flow[op[j]] and delta & flow[arg[j]]:
                return False
    return True


def controls():
    check(renamed(((0, 4), 2), ((9, 3), 8)), 'renaming')
    for x, y in [((0, 1), (2, 2)), ((1, 1), (2, 3)), ((0,), (1,)), (G, W)]:
        check(not renamed(x, y), 'bad renaming')
    check(not derives((G, 1), 'N', [(G, 'N')]), 'N prefix')
    check(not derives(G, 'H', [(G, 'N')]), 'H from N')
    check(not derives((G, W), 'N', []), 'opaque g')
    check(not derives((2, W), 'H', []), 'inert head')
    check(derives((G, 1), 'N', [(G, 'H')]), 'H prefix')
    identity, constant = R.parse('λx.x'), R.parse('λx y.y')
    check(fill((G+1,), W) == (W+1,), 'under binder')
    check(fill(G, (identity, G)) == (identity, G), 'top substitution')
    check(need(identity, certificate(identity)), 'identity')
    check(not need(constant, [((constant, G), 'N')]), 'constant')
    check(not need(identity, []), 'no root')
    m = ddp(identity)
    flow = tag.flows(census(m))[3]
    check(no_omega(m, flow), 'identity flow')
    for i, values in enumerate(flow):
        if len(values) > 1:
            values.remove(next(iter(values - {i})))
            break
    check(not no_omega(m, flow), 'lost inclusion')
    for name in tag.OMEGA_CONTROLS:
        m = ddp(R.parse(name))
        check(not no_omega(m, tag.flows(census(m))[3]), 'Omega control ' + name)


def run(out, results, only):
    start = time.monotonic()
    controls()
    tally = Counter()
    sizes = Counter()

    def verify(c, route, requires_need=True, requires_flow=True):
        f = decode(c)
        if requires_need:
            proof = certificate(f)
            check(need(f, proof), f'NEED disagreement {c}')
            sizes[len(proof)] += 1
        if requires_flow:
            m = ddp(f)
            check(no_omega(m, tag.flows(census(m))[3]), f'flow disagreement {c}')
        tally[route] += 1
        if sum(tally.values()) % 1000 == 0:
            R.normalize.cache_clear()

    for c, v, why, result in table(out / 'normal.tsv'):
        if result != 'TAG-N' or (only and why != '-'):
            continue
        check(v == 'INF', c)
        verify(c, 'normal sole' if why == '-' else 'normal overlap')
        if sum(tally.values()) % 50000 == 0:
            print(sum(tally.values()), round(time.monotonic() - start, 1), flush=True)
    for c, n, v, why in table(out / 'targets.tsv'):
        if why == 'TAG-N':
            check(v == 'INF', c)
            verify(c, 'targets')
    for i in range(PARTS):
        for c, v, why, also in table(out / f'direct-{i:02d}.tsv'):
            if 'TAG-N' in also.split(','):
                check(v == 'INF', c)
                verify(c, 'direct sole' if why == 'TAG-N' else 'direct overlap')
        for c, v, _, _, _, _, route, _ in table(out / f'extra-{i:02d}.tsv'):
            if route == 'NEED':
                verify(c, 'BT needs', requires_flow=False)
    for c, need_status, *_ in rows(results / 'flow.tsv'):
        if need_status == 'yes':
            verify(c, 'optional need', requires_flow=False)
    for _, c, _, _, route in rows(results / 'normal-last.tsv'):
        if route == 'flow':
            verify(c, 'hand flow', requires_need=False)
    for c, route, *_ in rows(results / 'redex.tsv'):
        if route == 'wrapped':
            verify(c, 'wrapped flow', requires_need=False)
    for c, route in rows(results / 'supplement.tsv'):
        if route == 'W flow':
            verify(c, 'W flow', requires_need=False)
    print('verified', sorted(tally.items()))
    print('claim counts', sorted(sizes.items()), round(time.monotonic() - start, 1))


if __name__ == '__main__':
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('out', type=Path)
    ap.add_argument('results', type=Path)
    ap.add_argument('--only', action='store_true', help='skip TAG-N overlaps in the normal table')
    args = ap.parse_args()
    run(args.out, args.results, args.only)
