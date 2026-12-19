"""Cross-check every source term and every recorded development transfer."""
import argparse
from collections import Counter
from functools import cache
from math import prod
from pathlib import Path
import time

from normal14 import N, L, census, check, counts, decode, key, seal, tag
from raw14 import records


@cache
def shapes(n):
    """Unlabelled trees with (leaf depths, root is lambda, contains a redex)."""
    if n == 1:
        return (((0,), False, False),)
    result = [(tuple(d+1 for d in ds), True, red) for ds, _, red in shapes(n-1)]
    for k in range(1, n-1):
        for a, lam, r in shapes(k):
            for b, _, s in shapes(n-k-1):
                result.append((a+b, False, r or s or lam))
    return tuple(result)


def total(n):
    hist = Counter()
    for ds, _, red in shapes(n):
        hist[red] += prod(ds)
    return sum(hist.values()), hist[False], hist[True]


@cache
def skip(n, k, depth):
    return (counts(n-1, depth+1)[0]
            + sum(counts(m, depth)[0] * counts(n-1-m, depth)[0] for m in range(1, k)))


def rank(t, depth=0):
    """Size and ordinal in check.raw, computed from the parsed term alone."""
    if isinstance(t, int):
        return 1, t
    if len(t) == 1:
        k, i = rank(t[0], depth+1)
        return k+1, i
    k, i = rank(t[0], depth)
    m, j = rank(t[1], depth)
    n = k+m+1
    return n, skip(n, k, depth) + i * counts(m, depth)[0] + j


def check_all(out):
    start = time.monotonic()
    for n in range(1, N+1):
        a, b, _ = counts(n, 0)
        check(total(n) == (a, b, a-b), f'shape count {n}')
    print('unlabelled skeletons', len(shapes(N)), 'counts', total(N), flush=True)
    normal = out / 'normal.tsv'
    check(seal(normal), 'normal digest')
    with normal.open() as f:
        known = {line.split('\t')[0] for line in f}
    check(len(known) == b, 'normal set')
    steps, targets = Counter(), Counter()
    for i, code, j, goal in records(out):
        f = decode(code)
        check(rank(f) == (N, i), f'raw ordinal {i} {code}')
        steps[j] += 1
        op = census(f)
        if j == 0:
            check(code == goal and tag.C.step_normal(op) is None, code)
            known.remove(code)
        elif j == -1:
            check(goal == '-' and tag.C.step_normal(op) is not None, code)
        else:
            check(1 <= j <= 9 and 'AL' in code and len(goal) <= N, code)
            # Reproduce the number of rounds by the original implementation.
            u = f
            for _ in range(j):
                u = L.dev(u)
            check(key(u) == goal, f'development {i} {code}')
            # Independent strategy, different syntax and substitution code.
            nf = tag.C.normalize(op, 400, 4000)
            check(nf is not None and key(tag.to_check(nf)) == goal, f'normalization {i} {code}')
            targets[len(goal)] += 1
        if (i+1) % 250000 == 0:
            print(i+1, round(time.monotonic() - start, 2), flush=True)
    check(not known and sum(steps.values()) == a and steps[0] == b, 'coverage')
    print('steps', sorted(steps.items()))
    print('sizes', sorted(targets.items()))
    print('PASS', round(time.monotonic() - start, 2))


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('out', type=Path)
    check_all(ap.parse_args().out)
