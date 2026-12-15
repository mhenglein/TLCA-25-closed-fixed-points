"""The guarded row of §60 on a finite pair of printers. No enumeration."""
from check import (ap, counts, fields, head_path, i, k, k2, lam, normal,
                   omega, pair, parse, probes, shift, spine, step, theta, wh)
from row_tests import after, build


def probes_and_half():
    w = build(True)
    f = ap(w, w, i)
    for name, x in probes(None, f):
        h = fields(x)
        assert any(fields(ap(f, p)) == h for p in head_path(x, 36)), name
        counts["fixed probes"] += 1
    # Use the literal L_0^q(W,x), binder order d,t,z,q.
    h, fs = spine(wh(ap(w, w))[0][0][0])
    assert h == 0 and len(fs) == 2
    l0 = ((shift(fs[0], -1, 1),),)
    arg = pair(ap(0, 3, 3, 2, 1, 0), 1)
    body = after(ap(l0, 0, arg), 2)
    d = ((((body,),),),)
    assert normal(d)
    return f, d


def run():
    f, d = probes_and_half()
    tags = [i, k, k2, parse(omega), ap(parse(omega), k)]
    u = parse(theta)
    ref = fields(ap(u, u, f))[1]
    # Literal pair bracket under the variable z, using both its occurrences.
    seen = [set() for _ in range(5)]
    for tag in tags:
        def w(x):
            return ap(i, d, d, tag, x, i)

        r = (ap(f, pair(w(0), 0), k2),)
        v = ap(u, u, r)
        for x in (i, k, k2, parse(omega), ref, v):
            path = list(head_path(w(x), 6))
            assert len(path) == 6
            for j, t in enumerate(path[:-1]):
                fn, args = spine(t)
                assert lam(fn) and len(args) == 5-j and args[-1] == i
                assert t not in seen[j]
                seen[j].add(t)
                counts["pending stops"] += 1
            a, b = fields(ap(f, pair(w(x), x)))
            assert path[-1] == a
            counts["first row"] += 1
            if x == v:
                assert wh(v) == b
                counts["both rows"] += 1

    # Equivalent tags already meet before opening.
    alt = ap(i, k)
    a = ap(i, d, d, alt, k2, i)
    t, xs = spine(a)
    xs[2] = step(xs[2])
    assert ap(t, *xs) == ap(i, d, d, k, k2, i)
    print(counts)


if __name__ == "__main__":
    run()
