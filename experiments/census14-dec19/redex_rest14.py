"""The last redex cases. Match exactly the hypotheses in the note."""
import argparse
from collections import Counter
from pathlib import Path

from direct14 import R, residual
from normal14 import (PARTS, L, census, check, decode, develop, finish, seal, tag)


def prefixes(t):
    while R.is_app(t):
        yield t
        t = t[0]


def prefix_cycle(f):
    for j, t in enumerate(develop.path(f)):
        for k, m in enumerate(prefixes(t)):
            u = m
            for i in range(1, 5):
                if develop.size(u) > 250:
                    break
                try:
                    u = develop.dev(u)[0]
                except develop.Limit:
                    break
                for l, h in enumerate(prefixes(u)):
                    if h == m:
                        return j, k, i, l
    return None


def replay_cycle(f, witness):
    """Independent development, prefix traversal and comparison."""
    j, k, i, l = witness
    if j < 0 or k < 0 or i <= 0 or l < 0:
        return False
    for _ in range(j):
        f = L.dev(f)
    for _ in range(k):
        if not R.is_app(f):
            return False
        f = f[0]
    if not R.is_app(f):
        return False
    x = f
    for _ in range(i):
        x = L.dev(x)
    for _ in range(l):
        if not R.is_app(x):
            return False
        x = x[0]
    return x == f


def wrapped(r, s):
    # δ (λa b z_1 ... z_r. a a (K^s b)), K t = λ_.t
    return ((0, 0),), L.lam(2+r, ((r+1, r+1), L.lam(s, r+s)))


def power(f, n, w=0):
    for _ in range(n):
        w = f, w
    return w


def stage(r, s, n, k):
    """P_n(k) in the note, with one free variable."""
    b = wrapped(r, s)[1]
    t = 0
    for _ in range(n):
        t = L.lam(k*r, ((b, b), L.lam(k*s, L.shift(t, k*(r+s)))))
    return t


def test_wrapped(f, r, s):
    check(not tag.flow_check(tag.ddp(census(f)))[0], 'tag flow failed')
    for n in range(1, 7):
        t = stage(r, s, n, 0)
        check(L.dev(power(f, n)) == t, 'initial')
        for k in range(7):
            expected = stage(r, s, n, k+1)
            # Contract exactly the newly exposed calls, preserving B B.
            def close(u, depth):
                if not depth:
                    return u
                body = u
                for _ in range(k*r):
                    body, = body
                op, arg = body
                for _ in range(k*s):
                    arg, = arg
                arg = L.lam(k*s, close(arg, depth-1))
                return L.lam(k*r, L.inst(op[0], arg))
            check(close(L.dev(t), n) == expected, 'stage')
            check(R.E.frees(expected) == {0}, 'missing input')
            t = expected


def context(f, b):
    # λx y.(λz.z (x z)) (y K), K is a binary projection.
    return f == L.lam(2, (((0, (2, 0)),), (0, L.lam(2, b))))


def test_context(f, b):
    for n in range(1, 13):
        y, args = 0, []
        for _ in range(n):
            y = y, L.lam(2, b)
            args.append(y)
        t = 1, y
        for a in reversed(args):
            t = a, t
        check(tag.C.normalize(census(power(f, n)), 400, 4000) == census((t,)), 'spine')


def classify(f):
    witness = prefix_cycle(f)
    if witness:
        check(replay_cycle(f, witness), witness)
        return 'prefix', ','.join(map(str, witness))
    for r in range(3):
        s = 2-r
        if f == wrapped(r, s):
            test_wrapped(f, r, s)
            return 'wrapped', f'{r},{s}'
    for b in range(2):
        if context(f, b):
            test_context(f, b)
            return 'context', str(b)
    return '-', '-'


def pending(out):
    todo = residual(out)
    unknown = []
    for i in range(PARTS):
        p = out / f'direct-{i:02d}.tsv'
        check(seal(p), p)
        with p.open() as src:
            for code, line in zip(todo[i::PARTS], src, strict=True):
                c, status, *_ = line.split('\t')
                check(code == c, c)
                if status == 'UNKNOWN':
                    unknown.append(c)
    return sorted(unknown)


def run(out, report):
    check(replay_cycle(R.OMEGA, (0, 0, 1, 0)), 'positive')
    check(not replay_cycle(R.OMEGA, (0, 0, 0, 0)), 'no progress')
    check(not replay_cycle(R.OMEGA, (0, 0, 1, 1)), 'bad suffix')
    for name in ('λx.(λy.y y) (λy.y y)', '(λx y.y) ((λx.x x) (λx.x x))'):
        check(classify(R.parse(name))[0] == '-', 'inert off the spine')
    hist = Counter()
    with report.open('w') as dest:
        print('prefix', 'route', 'parameters', 'operator', sep='\t', file=dest)
        for code in pending(out):
            f = decode(code)
            reason, proof = classify(f)
            hist[reason] += 1
            print(code, reason, proof, R.show(f), sep='\t', file=dest)
    print('redex follow-up', sorted(hist.items()))


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('out', type=Path)
    ap.add_argument('report', type=Path)
    args = ap.parse_args()
    run(args.out, args.report)
