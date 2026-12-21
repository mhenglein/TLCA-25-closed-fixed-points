"""Adversarial checks for route-c-screens.md. Paths index tuple children."""
import beta
from check import terms
from held import both
from trace_width import DELTA, I, K, OMEGA
from unpadded import binary, packet, shield


def at(t, p):
    for i in p:
        t = t[i]
    return t


def below(p, q):
    return p[:len(q)] == q


def uses(t, d=0):
    if isinstance(t, int):
        if t == d:
            yield ()
        return
    for i, sub in enumerate(t):
        for p in uses(sub, d + beta.lam(t)):
            yield (i,) + p


def carry(t, bits, p):
    """Transport arbitrary OR marks across the contraction at p."""
    l = p + (0,)
    h = l + (0,)
    a = p + (1,)
    copies = [p + q for q in uses(at(t, h))]
    result = {}

    def add(q, b):
        if b:
            result[q] = result.get(q, 0) | b

    for q, b in bits.items():
        if not below(q, p) or p == q:
            add(q, b)
        elif q == l:
            add(p, b)
            for c in copies:
                add(c, b)
        elif below(q, h):
            add(p + q[len(h):], b)
        else:
            assert below(q, a)
            for c in copies:
                add(c + q[len(a):], b)
    return result


def same(t, u, bits, p=()):
    if p in bits:
        return True
    if isinstance(t, int) or isinstance(u, int):
        return t == u
    return len(t) == len(u) and all(same(v, u[i], bits, p+(i,))
                                    for i, v in enumerate(t))


def lifts():
    # Keep two outer binders to let the independent named reducer
    # replay each step of the restored open expression.
    seen = blocked = redexes = 0

    def visit(t, u, bits, fuel):
        nonlocal seen, blocked, redexes
        seen += 1
        assert same(t, u, bits)
        assert all(at(t, q) is not None for q in bits)
        if not fuel:
            return
        steps = dict(both(u))
        for p, r in both(t):
            redexes += 1
            if any(below(p+(0,), q) for q in bits):
                blocked += 1
                v = u
            else:
                v = steps[p]
            visit(r, v, carry(t, bits, p), fuel-1)

    for size in range(3, 8):
        for t in terms(size, 2):
            x, y = tuple(uses(t)), tuple(uses(t, 1))
            if not (x and y):
                continue
            bits = {(0, 0)+p: b for ps, b in ((x, 1), (y, 2)) for p in ps}
            for a, b in ((I, K), (K, DELTA), (DELTA, I), (I, OMEGA)):
                r = beta.subst(beta.subst(t, a), b)
                visit(((r,),), ((t,),), bits, 3)
    print(seen, "partial lifts,", blocked, "skips among", redexes, "edges")
    assert blocked and redexes > blocked


def peaks():
    # Follow the other redex's actual residuals. Use different bits
    # for all original nodes, including variable occurrences.
    def paths(t, p=()):
        yield p
        if not isinstance(t, int):
            for i, u in enumerate(t):
                yield from paths(u, p+(i,))

    def arm(t, bits, p, q):
        r = at(t, p)
        if below(q, p+(1,)):
            rest = [p+c+q[len(p)+1:] for c in uses(r[0][0])]
        elif below(q, p+(0, 0)):
            rest = [p+q[len(p)+2:]]
        else:
            rest = [q]
        for s in [p] + rest:
            bits = carry(t, bits, s)
            t = dict(both(t))[s]
        return t, bits

    n = 0
    for size in range(7, 11):
        for t in terms(size, 0):
            steps = [p for p, _ in beta.steps(t)]
            if len(steps) < 2:
                continue
            bits = {p: 1 << i for i, p in enumerate(paths(t))}
            for i, p in enumerate(steps):
                for q in steps[:i]:
                    assert arm(t, bits, p, q) == arm(t, bits, q, p)
                    n += 1
    print(n, "labelled peaks through size 10")


def displays():
    # A syntactic shield alone fails. Restoring x under a screen can
    # introduce dependence on its own local b even if x:=K I hid it.
    assert shield(packet(I))
    assert I in beta.cone((packet(I), I)).parents
    x = beta.parse(r"\x b.b (x b)")
    closed = x, (K, I)
    assert packet(I) in beta.cone(closed).parents
    assert tuple(uses(x[0][0][1])) == ((1,),)
    # Copy a binary screen under a binder. Its V contains a second,
    # independent screen. A substitution changes both protected fields.
    box = beta.parse(r"\r z.z (\b.b (r b) (\c.c (r c))) (\d.d (r d))")
    count = 0
    for arg in (I, K, DELTA, (K, OMEGA)):
        cone = beta.cone((box, arg), 1000)
        assert cone.complete
        for t in cone.parents:
            both(t)
            if beta.lam(t):
                a, b = t[0][0][1], t[0][1]
                assert shield(a) == (0, 0, 1)
                assert shield(a[0][1]) == shield(b) == (0, 1)
                count += 1
    # A first-field change does not hide a second-field atom.
    assert binary(I, (OMEGA, I))[0][1] == (OMEGA, I)
    print(count, "nested display endpoints, capture and consumption controls")


if __name__ == "__main__":
    displays()
    lifts()
    peaks()
