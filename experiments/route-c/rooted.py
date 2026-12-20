"""Negative controls and a finite model of the path tests in route-c-rooted.md."""
from itertools import product

from beta import cone, parse
from predecessor import I, fire, omega


def replay():
    # Identical literal zeros can have different origins. Compare reductions
    # with the supplied zero replaced by I before firing. fire uses two reducers.
    erase = parse(r"\x.(\z.z z)(\z.z z)")
    project = I
    copy = parse(r"\x.x x")
    assert fire((erase, omega)) == fire((project, omega)) == omega
    assert fire((erase, I)) == omega != fire((project, I))
    assert fire((copy, I)) == (I, I)
    assert fire((copy, omega)) == (omega, omega)
    c = cone(omega)
    assert c.complete and set(c.parents) == {omega}
    # If the only ground test is T(b,Ω), the constant H^e Ω passes.
    # If the list can print Ω, even a periodic path can end in Ω.
    def terminals(prints, depth):
        terms = {'fixed'}
        for _ in range(depth):
            terms = terms | prints
        return terms
    for k in range(1, 7):
        assert omega not in terminals({'fixed', 'cycle'}, k)
        assert omega in terminals({'fixed', omega}, k)


def test_bounds():
    # b fixed, c0 c1 periodic, two disjoint forward rays, one two-sided
    # history. Keep actual names for equality checks. Truncate only the
    # candidates, never the successor (no wraparound at a depth cutoff).
    periodic = [('b', 0), ('c', 0), ('c', 1)]
    pts = periodic + [(kind, h) for kind in 'uv' for h in range(10)]
    pts += [('h', h) for h in range(-3, 4)]

    def deep(t, k):
        return t[0] not in 'uv' or t[1] >= k

    def power(t, k):
        name, h = t
        if name == 'b':
            return t
        if name == 'c':
            return name, (h+k) % 2
        return name, h+k

    def paths(t, k):
        # A traversal of length k either leaves the old route at some
        # step, or walks only to predecessors. All print values allowed.
        if not deep(t, k):
            return None
        if t in periodic:
            return periodic
        return periodic + [(t[0], t[1]-k)]

    tried = admitted = shallow = 0
    for d, e, m, n in product(range(1, 4), repeat=4):
        limit = max(d+n, m, e)
        for p in pts:
            if p in periodic:
                continue
            for y in pts:
                tried += 1
                # Require y=T(p,y) to pass both selected path tests.
                if deep(y, m) and deep(y, d) and p not in paths(y, d):
                    continue
                if deep(p, n) and deep(y, e) and y not in paths(y, e):
                    continue
                admitted += 1
                assert not deep(y, limit)
                if deep(p, n):
                    assert not deep(y, e)
                    shallow += 1
                for z in pts:  # z=T(a,y), a fixed
                    if deep(z, e) and y not in paths(z, e):
                        continue
                    assert not deep(z, limit+e)
                    if deep(p, n):
                        assert not deep(z, 2*e)
                    if deep(z, e):
                        assert z == power(y, e)
    assert 0 < shallow < admitted < tried
    print(tried, 'cases,', admitted, 'pass both path tests,', shallow,
          'of these have deep p')


if __name__ == '__main__':
    replay()
    print('erasure, copying, and forbidden diagonal controls passed')
    test_bounds()
