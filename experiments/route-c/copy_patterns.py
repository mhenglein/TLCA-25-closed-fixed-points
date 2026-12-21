"""Project actual beta steps. Two-slot stub for the exterior list field."""
from beta import parse, lam, app, subst
from directions import D, Di, I, K, O, tag
import reference

left = (0, 0, 1)
right = (0, 1)
L = '(λd x k.k x (d d x))'
R = f'(λr k.k ({I} {I}) (r r))'
Q = f'({R} {R})'
M = f'((λx.{L} {L} x) {Q})'
X = f'(λx m q h a.a m (x x (λk.k q m) (λk.k {I} q) h))'
src = parse(f'{X} {X} {M} {Q} {O}')


def get(t, p):
    for i in p:
        t = t[i]
    return t


def uses(t, d=0):
    if isinstance(t, int):
        if t == d:
            yield ()
    else:
        for i, u in enumerate(t):
            for p in uses(u, d + lam(t)):
                yield (i,) + p


def fire(t, p):
    if not p:
        assert app(t) and lam(t[0])
        return subst(t[0][0], t[1])
    i = p[0]
    return t[:i] + (fire(t[i], p[1:]),) + t[i+1:]


def residual(t, p, q):
    # Image of redex p under one contraction q.
    if p == q:
        return set()
    if p[:len(q)] != q:
        return {p}
    s = p[len(q):]
    if s[0] == 1:
        return {q+u+s[1:] for u in uses(get(t, q)[0][0])}
    assert s[:2] == (0, 0)
    return {q+s[2:]}


def develop(t, old, other=()):
    other = set(other)
    for q in sorted(old, key=len, reverse=True):
        other = {u for p in other for u in residual(t, p, q)}
        t = fire(t, q)
    return t, other


def replay(t, path):
    for r in path:
        t = develop(t, r)[0]
    return t


def project(t, path, across):
    # Tile by parallel developments, checking both endpoints at every tile.
    base = t
    for h in across:
        t = base
        base = develop(t, h)[0]
        projected = []
        for v in path:
            th, v1 = develop(t, h, v)
            tv, h1 = develop(t, v, h)
            assert develop(th, v1)[0] == develop(tv, h1)[0]
            if v1:
                projected.append(v1)
            h, t = h1, tv
        path = projected
    return path


def singles(*ps):
    return [{p} for p in ps]


def cut(path, prefix):
    s = [{p[len(prefix):] for p in r if p[:len(prefix)] == prefix}
         for r in path]
    return [r for r in s if r]


def unfold(p):
    return singles(p+(0,), p)


a = singles((0, 0, 0), (0, 0), (0,), (), right+left+right)
b = singles(left) + unfold(left) + singles(right, right+left)
assert get(replay(src, a), right) == replay(src, b)


def view(n):
    # n+1 copies under x and n cells of Q. Keep the outer beta step.
    return sum((unfold((0, 0)+right*j) for j in range(n+1)), []) + [
        {(1,)+right*j} for j in range(n)]


def select(t, row, col):
    # Follow row tail calls, first, then column tail calls, first.
    for second in [True]*row+[False]+[True]*col+[False]:
        t = (t, parse('(λu v.v)' if second else K))
        t = replay(t, singles((), (0,), ()))
    return t


def observe(i):
    # Put the selected identity in the actual observed operator of D.
    t = (parse('λi.'+Di), i)
    for p in ((), tag+(0,), tag):
        names, _ = reference._named(t, [], 0)
        other = reference._debruijn(reference._contract(names, p), [])
        t = fire(t, p)
        assert t == other
    assert t == parse(D)


def check(n, path):
    t = parse(M)
    via = view(n)
    v = replay(t, via)
    p = project(t, path, via)
    assert p[0] == {()}
    after = fire(v, ())
    assert all(get(after, right*j+left) == v[1] for j in range(n+1))
    all_steps = [q for r in p[1:] for q in r]
    expected = {right*j+left+right*k+left
                for j in range(n+1) for k in range(n-j)}
    assert len(all_steps) == len(expected) and set(all_steps) == expected
    assert all(get(after, q) == parse(f'{I} {I}') for q in expected)
    # Replay the control without assuming that row boundaries are retained.
    end = replay(v, p)
    assert develop(after, expected)[0] == end
    for j in range(n+1):
        for k in range(n):
            test = select(after, j, k)
            assert test == parse(f'{I} {I}')
            assert select(end, j, k) == (parse(I) if j+k < n else test)
    if n:
        observe(select(after, n-1, 0))
    print(n+1, 'distinct copy patterns;', len(expected), 'residual I I steps')


if __name__ == '__main__':
    e = []
    for i in range(1, 10):
        e = b + cut(project(src, e, a), right)
        exposed = cut(project(src, e, a), left)
        assert exposed == cut(e, left)
        check(i-1, exposed)
