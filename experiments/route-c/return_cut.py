"""Persistent steps and delayed cancellation. The field is a two-child stub."""
from beta import parse, steps
from copy_patterns import (cut, get, left, project, replay, right,
                           singles)
from recurrence import mark, erase, at, matrix
from collections import Counter
import reference

H = '(λx.f x (x (λp.p x (λv.v))))'
T = f'(λy.g y (y (λx u.u {H} x)))'
D = f'(λf g.{H} {T})'
O = '((λw.w w) (λw.w w))'


def raise_root(t, amount):
    return amount + t[0], t[1]


def tracked(t, pos, charge):
    if pos:
        w, v = t
        i = pos[0]
        return w, v[:i]+(tracked(v[i], pos[1:], charge),)+v[i+1:]
    fn, arg = t[1]
    assert len(fn[1]) == 1
    inherit = Counter({(s, d+charge): v for (s, d), v in fn[0].items()})

    def lift(u, n, depth=0):
        w, b = u
        if isinstance(b, int):
            return w, b+n if b >= depth else b
        return w, tuple(lift(x, n, depth+(len(b) == 1)) for x in b)

    def sub(u, depth=0):
        w, b = u
        if isinstance(b, int):
            if b == depth:
                return raise_root(lift(arg, depth), w+inherit)
            return w, b-int(b > depth)
        return w, tuple(sub(x, depth+(len(b) == 1)) for x in b)

    return raise_root(sub(fn[1][0]), t[0]+inherit)


def turns(n):
    t = parse(D)
    paid = free = mark(t)
    path = []
    for j in range(6*n):
        [(p, t1)] = steps(t)
        assert dict(reference.steps(t)) == {p: t1}
        paid = tracked(paid, p, int(j % 6 == 0))
        free = tracked(free, p, 0)
        assert erase(paid) == erase(free) == t1
        path.extend(singles(p))
        t = t1
    return t, path, paid, free


def excess(paid, free):
    a, b = matrix(paid), matrix(free)
    for p in a:
        support = {s for s, d in b[p]}
        if {s for s, d in a[p] if d} == support:
            yield p, len(support)

def prefix(path, p):
    return [{p+q for q in group} for group in path]


def ring(n, step, end):
    names = ['r'+str(i) for i in range(n)]
    rotated = ' '.join(names[1:] + names[:1])
    y = f"(λy {' '.join(names)} t a.a r0 (y y {rotated} t))"
    src = parse(' '.join([y, y]+[D]*n+[O]))
    reg = [(0,)*(n-i)+(1,) for i in range(n)]
    b = prefix(step, reg[-1])
    head = singles(*[(0,)*k for k in range(n+1, -1, -1)])
    a = head + prefix(b, right)
    opened = replay(src, a)
    assert get(opened, right) == replay(src, b)
    # Check the first head step contributes to the interior
    # even when it is the only step charged.
    y_arg = (0,)*(n+1)+(1,)
    w = mark(src)
    for i, group in enumerate(a):
        [pos] = group
        w = tracked(w, pos, int(i == 0))
    assert erase(w) == opened
    assert (y_arg, 0) in at(w, right+y_arg)[0]
    assert any(h for _, h in at(w, right+y_arg)[0])
    e = []
    for j in range(n+2):
        x = replay(src, e)
        p = project(src, a, e)
        q = project(src, e, a)
        nxt = b+cut(q, right)
        assert nxt[:len(e)] == e
        assert len(nxt) == min(n, j+1)*len(step)
        target = replay(x, p)
        assert target == replay(opened, q)
        assert get(target, right) == replay(src, nxt)
        assert cut(q, left) == (step if j >= n else [])
        assert get(target, left) == (end if j >= n else parse(D))
        assert p[:len(head)] == head
        if j < n:
            assert nxt[len(e):] == prefix(step, reg[n-j-1])
        else:
            assert p == head and nxt == e
        e = nxt


if __name__ == '__main__':
    for m in range(1, 5):
        end, path, paid, free = turns(m)
        witnesses = [(p, k) for p, k in excess(paid, free)
                     if p and all(s for s, _ in at(free, p)[0])]
        assert bool(witnesses) == (m == 4)
    print("four turns, strict output and predecessor count:", witnesses[0])
    for n in range(1, 5):
        ring(n, path, end)
        print(n, "registers, first empty increment:", n)
