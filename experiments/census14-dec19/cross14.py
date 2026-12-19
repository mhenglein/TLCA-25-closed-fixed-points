"""Try all six redexes13 CROSS tests on every transfer to a ONE target."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import time

from baseline14 import table, R
from normal14 import check, decode
from raw14 import records
from stress14 import second_loss


def cross(out, limit=None):
    start = time.monotonic()
    expected = {c: int(k) for c, v, k, _ in table(out / 'power-targets.tsv') if v == 'ONE'}
    wrong = {'cycle': R.t_cycle, 'inert': R.t_route, 'head': R.t_head}
    check(len(R.CROSS) == 6 and R.MUTATION is None, 'upstream tests')
    hits, loss = {}, Counter()
    count = 0
    for ordinal, c, j, target in records(out):
        if j <= 0 or target not in expected:
            continue
        f = decode(c)
        for fn in R.CROSS:
            check(fn(f) is None, f'conflict {c} {fn.__name__}')
        for mutation, fn in wrong.items():
            if mutation in hits:
                continue
            R.MUTATION = mutation
            try:
                if fn(f) is not None:
                    hits[mutation] = (ordinal, c)
            finally:
                R.MUTATION = None
        k = second_loss(f, 'leftmost')
        check(k is None or k == expected[target], f'power disagreement {c}')
        loss[k or 0] += 1
        count += 1
        if count % 2000 == 0:
            R.normalize.cache_clear()
        if count % 100000 == 0:
            print(count, round(time.monotonic() - start, 1), flush=True)
        if limit is not None and count == limit:
            break
    print('transferred ONE', count, 'source powers', sorted(loss.items()), 'mutations', hits)
    if limit is None:
        check(count == 792421 and hits.keys() == wrong.keys(), 'coverage')
        print('PASS', round(time.monotonic() - start, 1))


if __name__ == '__main__':
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('out', type=Path)
    ap.add_argument('--limit', type=int, help='pilot only, no full coverage claim')
    args = ap.parse_args()
    cross(args.out, args.limit)
