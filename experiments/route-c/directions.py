"""Full bracket words on a two-slot field stub. No printer or display oracle."""
from itertools import product

import reference
from beta import parse
from recurrence import at, erase


def label(t, p=()):
    return (p,), (tuple(label(u, p+(i,)) for i, u in enumerate(t))
                  if isinstance(t, tuple) else t)


def prefix(v, kind, binder, term):
    return v + ((kind, binder),) + term[0], term[1]


def step(t, path):
    w, body = t
    if path:
        i = path[0]
        return w, body[:i] + (step(body[i], path[1:]),) + body[i+1:]
    op, arg = body
    assert len(op[1]) == 1

    def replace(u, n=0):
        v, b = u
        if isinstance(b, tuple):
            return v, tuple(replace(c, n+(len(b) == 1)) for c in b)
        if b == n:
            # All operands except r in I r are closed. That r is inserted
            # directly, without crossing a binder.
            return prefix(v, 'A', op[0], arg)
        return v, b - (b > n)

    return prefix(w, 'R', op[0], replace(op[1][0]))


def fire(t, p=()):
    # Compare the whole closed term with an independent named contraction.
    names, _ = reference._named(erase(t), [], 0)
    expected = reference._debruijn(reference._contract(names, p), [])
    t = step(t, p)
    assert erase(t) == expected
    return t


def fill(w, cols):
    out = []
    for s in w:
        if s and s[0] in ('R', 'A'):
            out.append((s[0], fill(s[1], cols)))
        else:
            out.extend(at(cols, s)[0])
    return tuple(out)


def branches(w):
    yield ''
    for s in w:
        if s and s[0] in ('R', 'A'):
            for b in branches(s[1]):
                yield s[0]+b


I = '(λu.u)'
J = '(λu v.u v)'
K = '(λu v.u)'
C = '(λu v w.u w (v w))'
D = f'(λr q.q {J} {I} {I} {I} (q {J} {C} {K} {I} r (r r q)))'
Di = D.replace('(r r q)', '((i r) r q)')
G = f'(λg i k.k {Di} (g g (i {I})))'
z = f'({G} {G} {I})'
O = '((λu.u u) (λu.u u))'
W = '(λw d h a.a d (w w d h))'
Y = f'(λy t h a.a {D} ({W} {W} (t {K}) h) (y y (t (λu v.v)) h))'
X = f'(λx t h a.a {D} ({Y} {Y} t h) (x x (λk.k {D} t) h))'
source = parse(f'{X} {X} {z} {O}')
child = (0, 1)
first = (0, 0, 1)
tag = (0, 0, 1, 1, 0, 0)
assert at(label(parse(D)), tag)[1] == 1


def open_field(t):
    for p in ((0, 0), (0,), ()):
        t = fire(t, p)
    return t


def expand(t, p):
    assert erase(at(t, p)) == parse(z)
    for q in ((0,), (), first+tag, child+(1,)):
        t = fire(t, p+q)
    assert erase(at(t, p)) == parse(f'λk.k {D} {z}')
    return t


def choose(t):
    # Project either component of a pair in the register.
    p = child
    if erase(at(t, p+(0,))) == parse(z):
        t = expand(t, p+(0,))
    for q in ((), (0,), ()):
        t = fire(t, p+q)
    return t


def read(t, depth, returns=2, skips=0):
    for _ in range(skips):
        t = at(open_field(t), child)
    t = at(open_field(t), first)
    for _ in range(depth):
        t = choose(at(open_field(t), child))
    t = choose(at(open_field(t), first))
    assert erase(at(t, child)) == parse(D)
    w = at(t, child+tag)[0]
    for _ in range(returns):
        u = open_field(t)
        assert at(u, first+tag)[0] == w
        t = at(u, child)
    return w


def check():
    x = label(source)
    a = at(open_field(x), child)
    b = expand(x, child)
    assert erase(a) == erase(b)
    u = label(erase(b))
    for k in range(9):
        v = read(u, k)
        w = read(x, k)
        assert fill(v, b) == w == read(b, k)
        after = fill(v, a)
        assert after == read(a, k)
        if k:
            assert after == prior
        else:
            assert len(after) == 1
            # The first literal comes from the left half. All later
            # literals come from the right half.
            assert fill(after, b) == after
            right = fill(after, a)
            assert len(right) == 1 and right != after
            assert fill(right, a) == fill(right, b) == right
        if not k:
            left_literal, right_literal = after, right
        assert read(x, k, skips=k+1) == left_literal
        assert read(x, k, skips=k+2) == right_literal
        assert read(x, k, skips=k+3) == right_literal
        prior = w
        paths = set(branches(w))
        assert all(''.join(s) in paths for s in product('RA', repeat=k+1))
        print(k, 'max depth', max(map(len, paths)), 'full binary depth >=', k+1)


if __name__ == '__main__':
    check()
