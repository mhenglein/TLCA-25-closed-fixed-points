"""Resumable TAG-N on size 14. Keep full tables outside Git."""
import argparse
from collections import Counter
from functools import cache
import hashlib
from pathlib import Path
import sys
import time
import paths14

HERE = Path(__file__).resolve().parent
SC = HERE.parent / 'small-census'
sys.path.insert(0, str(SC))
import tagneed as tag  # noqa: E402

sys.setrecursionlimit(100_000)
N = 14
PARTS = 32


@cache
def counts(n, depth):
    """All, normal, neutral. Neutral means variable head with normal arguments."""
    if n == 1:
        return depth, depth, depth
    total, body, _ = counts(n - 1, depth + 1)
    neutral = 0
    for k in range(1, n - 1):
        a, _, b = counts(k, depth)
        x, y, _ = counts(n - k - 1, depth)
        total += a * x
        neutral += b * y
    return total, body + neutral, neutral


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def sha(file):
    with file.open('rb') as src:
        return hashlib.file_digest(src, 'sha256').hexdigest()


def seal(p):
    stamp = p.with_suffix('.sha256')
    if p.exists() and stamp.exists():
        check(sha(p) == stamp.read_text().strip(), f'digest mismatch {p}')
        return True
    return False


def finish(p):
    tmp = p.with_suffix('.partial')
    digest = sha(tmp)
    tmp.replace(p)
    stamp = p.with_suffix('.sha256')
    stamp.with_suffix('.new').write_text(digest + '\n')
    stamp.with_suffix('.new').replace(stamp)


def indices(i):
    check(0 <= i < PARTS, f'bad shard {i}')
    return range(i, counts(N, 0)[1], PARTS)


def run(out, parts):
    out.mkdir(parents=True, exist_ok=True)
    t = time.monotonic()
    ops = tag.C.normals(N, 0)
    total, normal, _ = counts(N, 0)
    print(f'{total} closed, {normal} normal, {total-normal} with redexes', flush=True)
    check(len(ops) == normal, 'normal count')
    for i in parts:
        target = out / f'tag-{i:02d}.tsv'
        if seal(target):
            continue
        tally = Counter()
        with target.with_suffix('.partial').open('w', encoding='utf8') as f:
            for k in indices(i):
                status, why = paths14.describe(tag, ops[k])
                tally[status] += 1
                print(k, status, why, tag.C.show(ops[k]), sep='\t', file=f)
        finish(target)
        print(i, dict(tally), round(time.monotonic() - t, 2), flush=True)


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('out', type=Path)
    ap.add_argument('parts', nargs='*', type=int, default=list(range(PARTS)))
    args = ap.parse_args()
    run(args.out, args.parts)
