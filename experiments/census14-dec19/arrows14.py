"""A finite test for persistence of a free variable in every open iterate.

See notes/census14-dec19.md. Each flag is a sufficient property. Absence
of a flag carries no information. Test a closed operator λx.t at S, T, V.
"""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from pathlib import Path

from normal14 import PARTS, census, check, decode, seal, tag

I, P, A, B, J, S, T, V = [1 << j for j in range(8)]
SCHEMES = (('S', S), ('T', T), ('V', V))


def close(r):
    if r & P:
        r |= A | B | T
    if r & I:
        r |= J
    if r & J:
        r |= A
    if r & T:
        r |= S
    if r & S:
        r |= V
    return r


def application(m, n):
    r = 0
    if m & J:
        r |= I
    if m & P or (m & A and n & P) or (m & S and n & A) or (m & V and n & J):
        r |= P
    if m & B or (m & T and n & B):
        r |= A
    return close(r)


@lru_cache(maxsize=30000)
def scope(t):
    if isinstance(t, int):
        return 1 << t
    if len(t) == 1:
        return scope(t[0]) >> 1
    return scope(t[0]) | scope(t[1])


def infer(t, ctx):
    """Drop assumptions on absent variables only. Index 0 is innermost."""
    if isinstance(t, int):
        return close(ctx[t])
    mask = scope(t)
    env = tuple(ctx[i] if (mask >> i) & 1 else 0 for i in range(mask.bit_length()))
    return derive(t, env)


@lru_cache(maxsize=120000)
def derive(t, env):
    if len(t) == 2:
        return application(infer(t[0], env), infer(t[1], env))

    def body(prop):
        return infer(t[0], (prop,) + env)

    arbitrary = body(0)
    r = arbitrary & P
    if arbitrary & A:
        r |= B
    if body(P) & P:
        r |= A
        if arbitrary & I:
            r |= J
    if body(A) & P:
        r |= S
        if body(B) & A:
            r |= T
    if body(J) & P:
        r |= V
    return close(r)


def scheme(f):
    check(len(f) == 1 and not scope(f), 'expected closed abstraction')
    for name, prop in SCHEMES:
        if infer(f[0], (prop,)) & prop:
            return name
    return '-'


def separation(f):
    op = census(f)
    if not tag.flow_check(tag.ddp(op))[0]:
        return 'flow'
    if tag.N.B.bt(op, assume_need=True) is None:
        return 'BT'
    return '-'


def run(out):
    # Attempt every one-class control, including constants. No short circuit.
    tally = Counter()
    extras = {}
    for i in range(PARTS):
        p = out / f'extra-{i:02d}.tsv'
        check(seal(p), p)
        with p.open() as src:
            for line in src:
                code, v, *_ = line.split('\t')
                extras[code] = v
    p = out / 'normal.tsv'
    check(seal(p), p)
    with p.open() as src:
        for line in src:
            code, v, *_ = line.split('\t')
            if v == 'UNKNOWN':
                v = extras.pop(code)
            if v == 'INF':
                continue
            f = decode(code)
            hit = scheme(f)
            if v == 'ONE':
                check(hit == '-', f'conflict {code} {hit}')
                tally['ONE controls'] += 1
            elif hit != '-':
                tally[hit + '/' + separation(f)] += 1
            else:
                tally['UNKNOWN'] += 1
    check(not extras, 'missing inputs')
    print('arrows', sorted(tally.items()))


if __name__ == '__main__':
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('out', type=Path)
    run(ap.parse_args().out)
