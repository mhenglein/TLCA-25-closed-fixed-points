"""Local adversarial controls for route-c-predecessor.md. Run with Python -B."""
from itertools import product

import reference
from beta import app, cone, lam, parse, steps

I = parse(r"\x.x")
K = parse(r"\x y.x")
omega = parse(r"(\x.x x)(\x.x x)")


def numeral(n):
    return parse(r"\f x." + "f ("*n + "x" + ")"*n)


def head(t):
    args = []
    while app(t):
        t, x = t
        args.append(x)
    return t, args[::-1]


def fire(t):
    # Contract the leftmost weak head redex with two independent reducers.
    op, args = head(t)
    assert lam(op) and args
    path = (0,)*(len(args)-1)
    u = next(u for p, u in steps(t) if p == path)
    named, _ = reference._named(t, [], 0)
    assert u == reference._debruijn(reference._contract(named, path), [])
    return u


def stages():
    # Literal five- and three-binder generators, E(t)=D(t)=t in this
    # arity-only test. Vary the receiver, including ones that erase or copy.
    f = parse(r"\a f g t y z.f f g t (a t) "
              r"((f f g (\u v.u (t u v)) y (g f g (\u v.u (t u v)))) z)")
    g = parse(r"\a f g t.(f f g (\u v.u (t u v)) (a t) "
              r"(g f g (\u v.u (t u v)))) (g f g t)")
    w = (omega, numeral(2))
    count = 0
    for a in [I, K, omega, parse(r"\u.u u"), parse(r"\u v.v")]:
        u, v = fire((f, a)), fire((g, a))
        tail = (((v, u), v), numeral(0))
        t = (((((u, u), v), numeral(0)), (a, w)), tail)
        for n in range(15):
            fn, args = head(t)
            assert lam(fn) and len(args) == 5 - n % 5
            if len(args) == 3:
                # Cannot be a clean stage ending in a numeral. First block
                # ends at G; later blocks end at a six-argument tail.
                assert args[-1] == tail or len(head(args[-1])[1]) == 6
            if len(args) == 5:
                assert args[2] == numeral(0)
            count += 1
            t = fire(t)
    return count


def rigid():
    # The projection of a zero is not the zero. All these complete cones
    # have only self-steps, including at the inert head under the operand.
    waits = [(omega, numeral(j+2)) for j in range(8)]
    controls = [omega, (omega, I), *waits]
    for t in controls:
        for x in (t, (t, K)):
            c = cone(x)
            assert c.complete and set(c.parents) == {x}
        assert (t, K) not in controls
    assert len(set(controls)) == len(controls)
    return len(controls)


def copies():
    # Two routes may agree in payload after filling. Track positions, not
    # terminal values. Off-route prints never give a second active slot.
    cases = 0
    for m in range(6):
        for d, e in product(range(m+1), repeat=2):
            if max(d, e) != m:
                continue
            n = m+4
            for z in (d, e):
                assert n-1-(m-z) == n+z-m-1 >= 0
            for old in product(range(2), repeat=m+1):
                live = [()]
                others = []
                for side in old:
                    others = [p+(j,) for p in others for j in (0, 1)]
                    others.append(live[0]+(1-side,))
                    live = [live[0]+(side,)]
                assert len(set(live+others)) == 2**(m+1)
                assert live == [old]
                cases += 1
    return cases


def forest():
    # Independent finite count of what a selected route can encounter
    # after any sequence of old-descents / fresh print choices. At height
    # zero the terminal is free. A periodic child can only print or repeat.
    def endings(height, prints, depth):
        vals = {height}
        for _ in range(depth):
            if 0 in vals:
                # We only run to depth <= height.
                raise AssertionError
            vals = {q-1 if isinstance(q, int) else q for q in vals
                    if q not in ('inert', 'probe')} | (
                        prints if vals - {'inert', 'probe'} else set())
        return vals

    good = {'periodic', 'inert'}
    for l in range(1, 11):
        assert 'probe' not in endings(l+1, good, l)
        # Printing every diagonal destroys the argument even with no links.
        assert 'probe' in endings(l+1, good | {'probe'}, l)

    count = 0
    for s in range(2, 13):
        for i, j in product(range(s), repeat=2):
            k, l = s-i, s-j
            # Number a possible outermost source layer from one.
            positions = [q for q in range(1, l+1) if l-q == k-1]
            assert positions == ([i-j+1] if i >= j else [])
            for q in positions:
                assert q+k-1 == l
                assert endings(q, good, q) == good | {0}
            count += 1
    return count


if __name__ == '__main__':
    print(rigid(), 'rigid terminals checked with projections')
    print(stages(), 'head stops replayed by two reducers')
    print(forest(), 'level tests; unrestricted diagonal control rejected')
    print(copies(), 'two-slot depth and position tests')
