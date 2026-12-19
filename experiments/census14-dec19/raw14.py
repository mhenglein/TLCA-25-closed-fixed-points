"""Generate size-14 syntax in raw order. Record transfers by complete developments."""
import argparse
from collections import Counter
from functools import cache
from itertools import islice
from pathlib import Path
import time

from normal14 import N, PARTS, L, check, counts, develop, finish, key, seal

TOTAL = counts(N, 0)[0]
L.raw = cache(L.raw)


def raw(n, d):
    """Same order as check.raw. Materialize only small subproblems."""
    if n <= 9:
        yield from L.raw(n, d)
        return
    for b in raw(n - 1, d + 1):
        yield (b,)
    for k in range(1, n - 1):
        for t in raw(k, d):
            for u in raw(n - k - 1, d):
                yield t, u


def transfer(f):
    for i, u in enumerate(develop.path(f)):
        if i and develop.size(u) <= N:
            code = key(u)
            if 'AL' not in code:
                return i, code
    return -1, '-'


def block(part):
    check(0 <= part < PARTS, 'bad part')
    return range(TOTAL * part // PARTS, TOTAL * (part + 1) // PARTS)


def run(out):
    start = time.monotonic()
    stream = raw(N, 0)
    for part in range(PARTS):
        span = block(part)
        target = out / f'raw-{part:02d}.tsv'
        if seal(target):
            for _ in islice(stream, len(span)):
                pass
            continue
        tally = Counter()
        with target.with_suffix('.partial').open('w') as f:
            for i in span:
                t = next(stream)
                code = key(t)
                check(len(code) == N, f'size {i}')
                j, goal = transfer(t) if 'AL' in code else (0, code)
                tally[j] += 1
                print(i, code, j, goal, sep='\t', file=f)
        finish(target)
        print(part, sorted(tally.items()), round(time.monotonic() - start, 2), flush=True)
    check(next(stream, None) is None, 'extra syntax')


def records(out):
    for part in range(PARTS):
        p = out / f'raw-{part:02d}.tsv'
        check(seal(p), f'missing raw shard {part}')
        with p.open() as f:
            for k, line in zip(block(part), f, strict=True):
                idx, code, step, target = line.rstrip('\n').split('\t')
                check(int(idx) == k, f'bad raw index {idx}, expected {k}')
                yield k, code, int(step), target


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('out', type=Path)
    run(ap.parse_args().out)
