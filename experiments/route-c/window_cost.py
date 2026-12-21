"""Two beta reducers for probes and stream links, then finite cost controls."""
from itertools import product
from beta import parse, steps, lam, app
from copy_patterns import get
from perfect import check_step


I = '(λx.x)'
K = [f'(λu v w.{s})' for s in 'uvw']
tag = '(λx y.x)'
tail = '(λy.y y)'

def pair(x, y):
    return f'(λk.k {x} {y})'


def row(x, y, z):
    return f'(λj.j {x} {y} {z})'


def field(r, x):
    s = f'(r {K[2]})'
    f = f'(λp q r y u.p p q r (a (r {K[0]})) ((p p q {s} y (q p q {s})) u))'
    g = f'(λp q r.(p p q {s} (a (r {K[1]})) (q p q {s})) (q p q r))'
    return f'(λa.{f} {f} {g} {r} (a {x}) ({g} {f} {g} {r}))'


def heads(t, p, k):
    for i in reversed(range(k)):
        t = check_step(t, p+(0,)*i)
    return t


def links():
    r = row(I, tag, tail)
    root = (0,)
    p = heads(parse(field(r, tag)), root, 5)
    q = heads(parse(field(r, I)), root+(1,), 3)
    # Choose the first projection at the front and the second in the child.
    p = heads(p, root+(0, 1, 1), 1)
    p = heads(p, root+(0, 1, 1), 3)
    q = heads(q, root+(1, 0, 0, 1, 1), 1)
    q = heads(q, root+(1, 0, 0, 1, 1), 3)
    assert p == q


def guard(t):
    # Add an outer variable and replace every application u v by i u v.
    def go(x, depth):
        if lam(x):
            return (go(x[0], depth+1),)
        if app(x):
            return ((depth, go(x[0], depth)), go(x[1], depth))
        return x
    return (go(t, 0),)


def decode(t, p, source):
    t = check_step(t, p)
    def clear(t, p, src):
        if lam(src):
            return clear(t, p+(0,), src[0])
        if app(src):
            t = clear(t, p+(0, 1), src[0])
            t = clear(t, p+(1,), src[1])
            return check_step(t, p+(0,))
        return t
    t = clear(t, p, source)
    assert get(t, p) == source
    return t


def probes():
    # A finite literal tail. No simulation of a universal enumerator.
    s = pair(I, 'z')
    d = '(d d ' + s + ')'
    v_text = '(λd z.' + pair('z', field(row(d, d, tail), d)) + ')'
    v = parse(v_text)
    ds = f'({v_text} {v_text} {s})'
    stream = row(ds, ds, tail)
    state = parse(tag)
    child_state = parse(pair(I, tag))
    assert heads(((v, v), state), (), 2) == parse(pair(tag, field(
        row(*([f'({v_text} {v_text} {pair(I, tag)})']*2), tail),
        f'({v_text} {v_text} {pair(I, tag)})')))
    layer = parse('(λz x.' + pair('z', field(stream, 'x')) + ')')
    change = parse('(λz.' + s + ')')
    transition = parse('(λt.λb.b t)')
    code = tuple(map(guard, [layer, change, transition]))
    ident = parse(I)
    for k in (1, 2, 5):
        body = parse('(λd p q l z t k.p ' + I + ' z (d ' + (I+' ')*k
                     + 'd p q l (q ' + I + ' z) (l ' + I + ' t)) k)')
        h = body
        for _ in range(k):
            h = (h,)
        for u in code+(h,):
            assert next(steps(u), None) is None
        def probe(z, t):
            out = h
            for u in (ident,)*k + (h,)+code+(z, t):
                out = (out, u)
            return out
        t = probe(state, ident)
        for j in range(k+6, 0, -1):
            assert app(t) and t[1] == ident
            t = check_step(t, (0,)*(j-1))
        assert lam(t)
        ctx = (0, 0, 1)
        t = decode(t, (0, 0, 0, 0), layer)
        t = decode(t, ctx+(0, 1, 0), change)
        t = decode(t, ctx+(1, 0), transition)
        t = check_step(t, ctx+(0, 1))
        newtag = (transition, ident)
        assert get(t, ctx) == probe(child_state, newtag)
        t = heads(t, (0,), 3)
        expected = heads(((layer, state), probe(child_state, newtag)), (), 2)
        assert t == expected


def prices():
    # An expensive exit can be chosen anew at every step.
    for costs in product((0, 2, 7), repeat=5):
        for p in range(10):
            alive = {p}
            bound = p
            for cost in costs:
                bound += max(1, cost) - 4
                alive = {v+j-4 for v in alive for j in (1, cost) if v+j >= 4}
                if alive:
                    assert max(alive) == bound
    # Mean bound vs pointwise bound. One unbounded spike per window.
    for n in range(2, 200):
        assert n + (n-1)*2 < n*3
        # A base can be hit at several offsets by one delayed source,
        # but scalar successor chains of distinct bases are disjoint.
        starts = [(i % (n+1), i % 4) for i in range(n)]
        covered = {a for j, (a, b) in enumerate(starts) if 2**j + b <= n}
        assert len(covered) < n+1


def thresholds():
    # Finite paths with repeated states. Compute the quotient directly
    # at each row, before comparing to the first target index.
    tests = 0
    for states in product(range(2), repeat=5):
        for targets in product(range(2), repeat=4):
            q = next((i+1 for i in range(4) if states[i+1] == targets[i]), 5)
            for n in range(5):
                outputs = []
                for tag_index in range(3):
                    value = ('zero', tag_index)
                    for i in reversed(range(n)):
                        if value[0] == targets[i]:
                            value = (targets[i], 'constant')
                        value = (states[i], value)
                    outputs.append(value)
                assert len(set(outputs)) == (3 if n <= q else 1)
                tests += 1
    print(tests, 'finite threshold checks with simulated pair links')


if __name__ == '__main__':
    links()
    probes()
    prices()
    thresholds()
    print('literal link, three probe delays, 243 cost tables, 198 windows passed')
