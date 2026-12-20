"""Tests for sections 89 and 90. No computation of the c.e. classifiers.

Finite maps are checked without assuming injectivity. Open beta calculations
use distinct free variables and substitute only the given flag equality.
A bounded failure is UNKNOWN.
"""
from collections import Counter
from itertools import product

from field_cycle import pack
from slot_states import abs_on
from zero_power import K, app, fill, normal, power, stats

results = Counter()


def iterate(h, e, z):
    for _ in range(e):
        z = h[z]
    return z


def cycles(h):
    # The stable range is computed independently of the return test.
    n = len(h)
    live = set(range(n))
    for _ in range(n):
        live = {h[x] for x in live}
    pred = {h[x]: x for x in live}
    assert len(pred) == len(live)
    for x in range(n):
        loop = any(iterate(h, i+1, x) == x for i in range(n))
        assert (x in live) == loop
    return pred


def blocks(n):
    dom = tuple(range(n))
    maps = {h: cycles(h) for h in product(dom, repeat=n)}
    for (f, pf), (h, ph) in product(maps.items(), repeat=2):
        results["systems"] += 1
        for pi in {dom, (0,)*n}:
            # Ordinary entries on the periodic inputs are mandatory.
            ordinary = {x: pi[x] for x in ph}
            for e in range(4):
                inputs = {z: iterate(h, e, z) for z in ph}
                for z, x in inputs.items():
                    if pi[x] not in pf:
                        continue
                    # N(b,z) is fixed by the baseline.
                    c = f[pi[x]]
                    assert ordinary[x] == pf[c]
                    results["diagonal"] += 1
                # For one t distinct from b only the row N(t,-)
                # remains free. Vary it over all maps. Equality of the
                # flag fixes both e and this row. Dropping a row entry
                # for a failed optional test cannot add a conflict.
                if not any(t != b for t in ph for b in dom):
                    continue
                for row in maps:
                    index = {}
                    for z, x in inputs.items():
                        if pi[x] in pf and row[z] in pf:
                            a = pf[row[z]]
                            assert index.setdefault(x, a) == a
                            results["extra"] += 1


def collisions():
    # Deliberate tag or premise losses. pi = id and b = 0.
    def visit(f, h, N, t, e, z, defect):
        x = iterate(h, e, z)
        pf, ph = cycles(f), cycles(h)
        assert t in ph and x in ph
        assert z in ph or defect == "transient"
        assert x in pf or defect == "projection"
        assert N[0][z] == f[x] or defect == "baseline"
        c = N[t][z]
        assert c in pf
        flag = None if t == 0 else (
            N, None if defect == "row" else t, None if defect == "power" else e)
        return (x, flag), pf[c]

    def compare(defect, f, h, N, l, r=None):
        key, a = visit(f, h, N, *l, defect)
        if r is None:
            other, d = (key[0], None), key[0]
        else:
            other, d = visit(f, h, N, *r, defect)
        assert key == other and a != d
        results[defect] += 1

    ident, flip, one = (0, 1), (1, 0), (1, 1)
    compare("transient", ident, one, (one, ident), (1, 1, 0), (1, 1, 1))
    compare("projection", one, ident, (one, ident), (0, 0, 0))
    compare("baseline", ident, ident, (one, ident), (0, 0, 0))
    compare("power", ident, flip, (one, ident), (1, 0, 1), (1, 1, 0))
    three = (0, 1, 2)
    compare("row", three, three, (three, three, (1, 2, 0)), (1, 0, 0), (2, 0, 0))


def syntax():
    f, x, y, z, j, q, r, tag, m, t = range(-1, -11, -1)

    def boxed(flag, u):
        return pack(app(j, pack(q, pack(flag, u))))

    H = abs_on([x], pack(app(f, app(x, K)), boxed(r, x)))
    # Open first projection, independent of the extra test.
    for d in range(1, 6):
        old = power(H, d-1, z)
        lhs = pack(app(m, t, z), boxed(tag, old))
        assert normal(app(lhs, K)) == app(m, t, z)
        results["projection_open"] += 1
        # After the given flag equation at b, compare the whole
        # abstraction with the original open axis. Test two sources.
        expected = normal(abs_on([z], power(H, d, z)), 2000)
        for head in (app(power(H, d, z), K), power(f, d, app(z, K))):
            term = abs_on([z], fill(pack(head, boxed(tag, old)), tag, r))
            assert normal(term, 2000) == expected
            results["axes"] += 1
    assert normal(abs_on([z], app(y, z))) != y
    assert normal(abs_on([z], app(H, z))) == normal(H)


if __name__ == "__main__":
    syntax()
    collisions()
    for size in range(1, 4):
        blocks(size)
    print(dict(sorted(results.items())), dict(stats))
