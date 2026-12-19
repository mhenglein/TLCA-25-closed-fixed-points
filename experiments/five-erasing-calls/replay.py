#!/usr/bin/env python3
"""Bounded cross-check of the five reductions in notes/five-erasing-calls.md."""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'unreadable-cycles'))
import returns as R

S, C = R.S, R.C
ROWS = [87, 89, 14, 21, 30]
Z = ('v', 0)
STEPS = 12


def wrap(i, t):
    return ('l', wrap(i - 1, C.shift(t, 1))) if i else t


def stage(row, k, t):
    """The completed shape at step k with a common argument t."""
    y = ('v', 0)
    x = C.shift(t, 1)
    ky = wrap(1, y)
    app = lambda a, b: ('a', a, b)
    if row == 1:
        def b(i):
            arg = ('l', wrap(1, app(('v', 1), y)))
            return ('l', wrap(i, app(app(y, arg), x)))
        p = q = i = j = 0
        for _ in range(k):
            p, q, i, j = p + max(i-q, 0), 1 + max(q-i, 0), j, j+1
        return wrap(p, C.rebuild(app(b(i), b(j)), [t]*q))
    if row == 2:
        def h(v):
            return ('l', wrap(1, app(y, C.shift(v, 1))))
        b = ('l', app(app(y, h(y)), x))
        r = app(b, h(b))
        if k == 0:
            return app(b, b)
        return app(r, t) if k == 1 else wrap(k-2, r)
    body = {3: app(y, app(app(y, ky), x)),
            4: app(app(y, ky), app(y, x)),
            5: app(app(app(y, y), x), ky)}[row]
    b = ('l', wrap(1, body))
    if row == 5 and k:
        return wrap(1, C.rebuild(app(b, b), [t] + [wrap(1, b)]*k))
    return wrap(k, app(b, b))


def open_parts(t):
    if not C.relative_free(t, 0):
        return False
    return t[0] == 'v' or all(open_parts(a) for a in t[1:])


def children(t):
    if t[0] == 'l':
        for s in children(t[1]):
            yield ('l', s)
    elif t[0] == 'a':
        f, u = t[1:]
        if f[0] == 'l':
            yield C.beta(f[1], u)
        for g in children(f):
            yield ('a', g, u)
        for v in children(u):
            yield ('a', f, v)


def distance(t, goal):
    row = {t}
    for steps in range(5):
        if goal in row:
            return steps
        if steps < 4:
            row = {q for p in row for q in children(p)}
    raise AssertionError('no path of length at most four found')


def dev(t):
    return R.index(R.sweep(R.named(t)))


def main():
    if not __debug__:
        raise SystemExit('Run without -O')
    terms = (R.CENSUS / 'unsettled-13.txt').read_text().splitlines()
    assert len(terms) == 126
    # Also put a reducible abstraction in every slot. Its development is λu.z u.
    test = S.parse('λa u.(λv.v u) a')[1]
    assert dev(test) == S.parse('λa u.a u')[1]
    for i, line in enumerate(ROWS, 1):
        f = S.parse(terms[line-1])
        target = stage(i, 0, Z)
        assert S.targets(f) == [('l', target)]
        assert target[1] == target[2]
        assert C.subst(target[1], 0, ('a', Z, Z)) == f[1]
        trace = []
        for k in range(STEPS):
            p = stage(i, k, Z)
            assert open_parts(p) and C.free_in(p, 0)
            assert len(list(children(p))) == 1
            d = distance(dev(p), stage(i, k+1, Z))
            trace.append(d)
            assert distance(dev(stage(i, k, test)), stage(i, k+1, dev(test))) == d
        print(line, trace)
    for line, control in zip((90, 111), R.CONTROLS, strict=True):
        assert terms[line-1] == control
        f = S.parse(control)
        assert S.one_class(f) == 2
        assert all(not open_parts(g[1]) for g in S.targets(f)) and S.targets(f)
        print(line, 'input erased by power 2')
    print('PASS')


if __name__ == '__main__':
    main()
