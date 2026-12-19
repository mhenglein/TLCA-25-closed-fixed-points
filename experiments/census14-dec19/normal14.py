"""Independent spine generation and simple tests. Join to TAG-N by indices."""
import argparse
from collections import Counter
from pathlib import Path
import time

from tag14 import N, PARTS, check, counts, finish, indices, seal, tag
import xcheck as X
import develop

L = X.audit
DIGITS = '0123456789abcd'


def key(t):
    """Prefix, one character per node, indices written in hexadecimal."""
    if isinstance(t, int):
        check(0 <= t < N, 'bad index')
        return DIGITS[t]
    if len(t) == 1:
        return 'L' + key(t[0])
    return 'A' + key(t[0]) + key(t[1])


def decode(s):
    chars = iter(s)

    def sub(depth):
        c = next(chars)
        if c == 'L':
            return (sub(depth + 1),)
        if c == 'A':
            return sub(depth), sub(depth)
        i = DIGITS.index(c)
        check(i < depth, f'free variable {s}')
        return i

    u = sub(0)
    check(next(chars, None) is None, 'trailing tree')
    return u


def census(t):
    if isinstance(t, int):
        return ('v', t)
    if len(t) == 1:
        return ('l', census(t[0]))
    return ('a', census(t[0]), census(t[1]))


def simple(t):
    name = L.simple(t)
    if name != '?':
        return ('ONE' if name == 'constant' else 'INF'), name
    witness = develop.erase(L.as_indices(t))
    return ('ONE', witness) if witness else ('UNKNOWN', '-')


def audit(out):
    start = time.monotonic()
    ops = L.normal(N, 0)
    check(len(ops) == counts(N, 0)[1], 'spine generator')
    for part in range(PARTS):
        target = out / f'audit-{part:02d}.tsv'
        if seal(target):
            continue
        tally = Counter()
        with target.with_suffix('.partial').open('w') as f:
            for i in indices(part):
                t = ops[i]
                u = L.as_indices(t)
                code = key(u)
                check(len(code) == N and decode(code) == u, code)
                v, reason = simple(t)
                tally[reason] += 1
                print(i, code, v, reason, sep='\t', file=f)
        finish(target)
        print(part, dict(tally), round(time.monotonic() - start, 2), flush=True)


def rows(out, name, part):
    p = out / f'{name}-{part:02d}.tsv'
    check(seal(p), f'missing {name} shard {part}')
    with p.open() as f:
        for k, line in zip(indices(part), f, strict=True):
            idx, *cols = line.rstrip('\n').split('\t')
            check(k == int(idx), f'bad {name} index {idx}, expected {k}')
            yield k, cols


def agree(code, verdicts):
    vs = set(verdicts)
    check(vs <= {'ONE', 'INF', 'UNKNOWN'}, f'invalid status {code} {vs}')
    vs.discard('UNKNOWN')
    check(len(vs) < 2, f'conflict {code}')
    return next(iter(vs), 'UNKNOWN')


def join(out):
    ops = tag.C.normals(N, 0)
    compare = {}
    for part in range(PARTS):
        for _, (code, status, reason) in rows(out, 'audit', part):
            check(code not in compare, f'repeated audit term {code}')
            compare[code] = status, reason
    pairs, why, counts_by_status = Counter(), Counter(), Counter()
    base = out / 'normal.tsv'
    with base.with_suffix('.partial').open('w') as f:
        for part in range(PARTS):
            for k, (st, note, name) in rows(out, 'tag', part):
                check(name == tag.C.show(ops[k]), f'wrong term {k}')
                code = key(tag.to_check(ops[k]))
                audit_status, reason = compare.pop(code)
                check((st, note) in {('TAG-N', 'need and (ii+)'), ('-', 'need not shown'),
                                      ('-', 'flow: Ω may stand as an operator')}, note)
                v = agree(code, [audit_status, 'INF' if st == 'TAG-N' else 'UNKNOWN'])
                pairs[st, audit_status] += 1
                counts_by_status[v] += 1
                why[reason, st] += 1
                print(code, v, reason, st, sep='\t', file=f)
    check(not compare, 'missing terms')
    finish(base)
    print('tag / audit', sorted(pairs.items()))
    print('audit / tag', sorted(why.items()))
    print('normal', sorted(counts_by_status.items()))


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('out', type=Path)
    ap.add_argument('task', choices=['audit', 'join'])
    args = ap.parse_args()
    (audit if args.task == 'audit' else join)(args.out)
